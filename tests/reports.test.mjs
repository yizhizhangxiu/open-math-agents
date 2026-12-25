// "Report an error" (lib/reports-core.ts, lib/reports.ts, app/api/proposals/report, app/owner/reports,
// components/ReportError.tsx): what is accepted, the limits on real tables (node:sqlite), what is kept and for how long,
// who may read or mark a report, that nothing else in the database changes, and that the switch is off by default.
// Run: node --experimental-strip-types --no-warnings --test tests/reports.test.mjs   (Node 22.15+, module.registerHooks)
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";
import ts from "typescript";
import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";

const ROOT = new URL("../", import.meta.url);
const source = (p) => readFileSync(new URL(p, ROOT), "utf8");
const stub = (code) => ({ url: "data:text/javascript," + encodeURIComponent(code), shortCircuit: true });
globalThis.T = { on: true, env: {}, cookie: undefined, known: true };
registerHooks({
  resolve(s, ctx, next) {
    if (s === "server-only") return stub("");
    if (s === "cloudflare:workers") return stub("export const env = globalThis.T.env;");
    if (s === "next/headers") return stub("export const cookies = async () => ({ get: () => globalThis.T.cookie && { value: globalThis.T.cookie } });");
    if (s === "next/navigation") return stub("export const notFound = () => { throw new Error('NOT_FOUND'); };");
    if (s === "next/server") return next("next/server.js", ctx);
    if (s === "@/lib/flags") return stub("export let REPORTS_ENABLED = true; globalThis.T.flag = (v) => { REPORTS_ENABLED = v; };");
    if (s === "@/lib/reports-problem") return stub("export const problemOnSite = () => globalThis.T.known;");
    if (s.startsWith("@/")) {
      const u = [".ts", ".tsx"].map((x) => new URL(s.slice(2) + x, ROOT)).find((x) => existsSync(x));
      assert.ok(u, s);
      return { url: u.href, shortCircuit: true };
    }
    return next(s, ctx);
  },
  load(url, ctx, next) {
    if (!url.endsWith(".tsx")) return next(url, ctx);
    return { format: "module", shortCircuit: true, source: ts.transpile(readFileSync(new URL(url), "utf8"), { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.ReactJSX }) };
  },
});
/** D1's API over node:sqlite; a batch is one transaction. */
function d1(db) {
  const st = (sql, args = []) => ({
    bind: (...a) => st(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    now: () => ({ results: db.prepare(sql).all(...args) }),
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => ({ meta: { changes: Number(db.prepare(sql).run(...args).changes) } }),
  });
  return {
    prepare: (sql) => st(sql),
    batch: async (list) => { db.exec("BEGIN"); try { const o = list.map((x) => x.now()); db.exec("COMMIT"); return o; } catch (e) { db.exec("ROLLBACK"); throw e; } },
  };
}
const core = await import("../lib/reports-core.ts");
const { REPORT_SCHEMA, listReports, markReport, saveReport } = await import("../lib/reports.ts");
const { ownerToken } = await import("../lib/proposals-core.ts");
const post = (await import("../app/api/proposals/report/route.ts")).POST;
const decide = (await import("../app/api/proposals/report/decide/route.ts")).POST;
const Page = (await import("../app/owner/reports/page.tsx")).default;
const Form = (await import("../components/ReportError.tsx")).default;

const KEY = "k".repeat(32), SALT = "salt".repeat(4), SITE = "https://lefttosolve.com";
function fresh() {
  const raw = new DatabaseSync(":memory:");
  raw.exec(source("migrations/proposals/0001_proposals.sql"));
  for (const s of REPORT_SCHEMA) raw.exec(s);
  Object.assign(T.env, { PROPOSALS_DB: d1(raw), PROPOSALS_OWNER_KEY: KEY, OMA_IP_SALT: SALT });
  T.cookie = undefined; T.known = true; T.flag(true);
  return raw;
}
const good = { domain: "math", problem: "Erdos1.erdos_1", reason: "statement", text: "The bound should be strict.", link: "", website: "" };
/** Each call from its own address, unless the test says one: the limit of a minute is in memory, for the whole file. */
let calls = 0;
const call = (body, headers = {}) => post(new Request(`${SITE}/api/proposals/report`, { method: "POST", headers: { origin: SITE, "cf-connecting-ip": `198.51.100.${++calls}`, ...headers }, body: typeof body === "string" ? body : JSON.stringify(body) }));
const count = (raw) => raw.prepare("SELECT COUNT(*) AS c FROM report").get().c;
const input = (more) => ({ ...core.validateReport(good).value, ...more });

test("five reasons; a text, and a real link only for a problem solved elsewhere", () => {
  assert.equal(core.REASONS.length, 5);
  assert.deepEqual(core.validateReport(good), { ok: true, value: { domain: "math", problem: "Erdos1.erdos_1", reason: "statement", text: "The bound should be strict.", link: null } });
  assert.equal(core.validateReport({ ...good, reason: "settled", text: "", link: "https://arxiv.org/abs/2401.00001" }).value.link, "https://arxiv.org/abs/2401.00001");
  for (const link of ["", "javascript:alert(1)", "https://u:p@example.org/x", "see arxiv", 7]) assert.equal(core.validateReport({ ...good, reason: "settled", link }).errors[0].field, "link");
  assert.match(core.validateReport({ ...good, reason: "settled", link: "https://аrxiv.org/abs/2401.00001" }).value.link, /^https:\/\/xn--/, "a look-alike host shows as what it is");
  const bad = core.validateReport({ domain: "x", problem: "../../a", reason: "no", text: "short" });
  assert.deepEqual(bad.errors.map((e) => e.field), ["problem", "reason", "text"]);
  assert.equal(core.validateReport({ ...good, text: "x".repeat(1001) }).ok, false);
  assert.equal(core.validateReport({ ...good, text: "bad\u0000 \u202Eorder of words" }).value.text, "bad order of words");
  for (const v of [null, [], {}, 5]) assert.equal(core.validateReport({ ...good, text: v }).ok, false);
});

test("the sender counted is an IPv4 address or the /64 of an IPv6 one", () => {
  assert.equal(core.sender("192.0.2.7"), "192.0.2.7");
  assert.equal(core.sender("2001:db8:1:2:3:4:5:6"), core.sender("2001:0DB8:0001:0002::9"));
  assert.notEqual(core.sender("2001:db8:1:2::1"), core.sender("2001:db8:1:3::1"));
  assert.equal(core.sender("2001:db8::1"), "2001:db8:0:0::/64");
  assert.equal(core.sender("::1"), "0:0:0:0::/64");
  assert.equal(core.sender(null), null);
});

test("one report: saved, with no name, no address and no hash shared with the proposals", async () => {
  const raw = fresh();
  const r = await call(good, { cookie: "__Host-session=someone", "cf-connecting-ip": "192.0.2.7" });
  assert.equal(r.status, 200);
  assert.equal(r.headers.get("cache-control"), "no-store");
  assert.deepEqual(await r.json(), { ok: true });
  const row = raw.prepare("SELECT * FROM report").get();
  assert.deepEqual(Object.keys(row), ["n", "domain", "problem", "reason", "body", "link", "status", "created_at", "decided_at", "ip_hash"]);
  assert.ok(!JSON.stringify(row).includes("192.0.2.7") && !JSON.stringify(row).includes("someone"));
  const { addressHash } = await import("../lib/proposals-core.ts");
  assert.notEqual(row.ip_hash, await addressHash("192.0.2.7", SALT));
  assert.equal(raw.prepare("SELECT COUNT(*) AS c FROM proposal").get().c, 0);
});

test("refused without a trace: another site, a bot, a bad body, an unknown problem, no database, the switch off", async () => {
  const raw = fresh();
  assert.equal((await call(good, { origin: "https://evil.example" })).status, 403);
  assert.deepEqual(await (await call({ ...good, website: "x" })).json(), { ok: true });
  for (const b of ["{", "[]", "null", '"x"']) assert.equal((await call(b)).status, 400);
  assert.equal((await call({ ...good, text: "x".repeat(9000) })).status, 413);
  T.known = false;
  assert.equal((await call(good)).status, 400);
  T.known = true; T.flag(false);
  assert.equal((await call(good)).status, 404);
  T.flag(true); T.env.PROPOSALS_DB = undefined;
  assert.equal((await call(good)).status, 503);
  T.env.PROPOSALS_DB = { batch: async () => { throw new Error("down"); }, prepare: () => ({ bind() { return this; } }) };
  assert.equal((await call(good)).status, 503);
  assert.equal(count(raw), 0);
});

test("closed while a secret is missing or too short: no button, nothing read, nothing stored, and the owner's page says which", async () => {
  const { reportsMissing, reportsOpen } = await import("../lib/reports-open.ts");
  const raw = fresh(), log = console.error, said = [];
  assert.deepEqual([reportsOpen(), reportsMissing()], [true, []]);
  console.error = (...a) => said.push(a.join(" "));
  try {
    for (const [name, values] of [["OMA_IP_SALT", [undefined, "", "oma", "short"]], ["PROPOSALS_OWNER_KEY", [undefined, "", "k".repeat(23)]], ["PROPOSALS_DB", [undefined]]]) for (const v of values) {
      const was = T.env[name];
      T.env[name] = v;
      assert.deepEqual([reportsOpen(), reportsMissing()], [false, [name]]);
      const r = await call("not even read");
      assert.equal(r.status, 503);
      assert.equal((await r.json()).error, "not_set_up");
      if (name === "OMA_IP_SALT") {
        T.cookie = await ownerToken(KEY);
        assert.match(renderToStaticMarkup(await Page({ searchParams: Promise.resolve({}) })), /Closed: the button is on no page and nothing is saved[^<]*OMA_IP_SALT/);
      } else await assert.rejects(Page({ searchParams: Promise.resolve({}) }), /NOT_FOUND/);
      T.env[name] = was;
    }
  } finally { console.error = log; }
  assert.equal(count(raw), 0);
  assert.ok(said.length === 8 && said.every((x) => /^reports: closed, missing [A-Z_]+$/.test(x)), "names only, never a value");
});

test("limits per sender, per problem and for the site; the same report twice is kept once", async () => {
  const raw = fresh(), db = T.env.PROPOSALS_DB, now = new Date("2026-12-24T12:00:00Z");
  assert.deepEqual(await saveReport(db, input(), "a", now), { ok: true });
  assert.deepEqual(await saveReport(db, input(), "a", now), { ok: true });
  assert.equal(count(raw), 1);
  const many = await Promise.all(Array.from({ length: 12 }, (_, i) => saveReport(db, input({ problem: `P${i}` }), "a", now)));
  assert.equal(many.filter((x) => x.ok).length, core.REPORTS_PER_ADDRESS - 1);
  assert.equal(many.at(-1).error, "too_many_from_you");
  for (let i = 0; i < 25; i++) await saveReport(db, input(), `b${i}`, now);
  assert.equal(raw.prepare("SELECT COUNT(*) AS c FROM report WHERE problem = 'Erdos1.erdos_1'").get().c, core.REPORTS_PER_PROBLEM);
  assert.equal((await saveReport(db, input(), "c", now)).error, "too_many_on_problem");
  for (let i = 0; i < 220; i++) await saveReport(db, input({ problem: `Q${i}` }), `d${i}`, now);
  assert.equal(count(raw), core.REPORTS_PER_SITE);
  assert.equal((await saveReport(db, input({ problem: "R" }), "e", now)).error, "too_many_today");
  assert.deepEqual(await saveReport(db, input({ problem: "R" }), "a", new Date(+now + 24 * 3600e3 + 1)), { ok: true }, "a day later");
});

test("the hash goes after a day, a closed report after 90 days, an open one stays", async () => {
  const raw = fresh(), db = T.env.PROPOSALS_DB, at = (d) => new Date(Date.parse("2026-12-24T12:00:00Z") + d * 24 * 3600e3);
  await saveReport(db, input(), "a", at(0));
  await saveReport(db, input({ problem: "X" }), "a", at(0));
  assert.equal(await markReport(db, 1, "handled", at(0)), true);
  assert.equal(await markReport(db, 99, "handled", at(0)), false);
  await listReports(db, "new", at(0.9));
  assert.equal(raw.prepare("SELECT COUNT(*) AS c FROM report WHERE ip_hash = 'a'").get().c, 2);
  await listReports(db, "new", at(1));
  assert.equal(raw.prepare("SELECT COUNT(*) AS c FROM report WHERE ip_hash <> ''").get().c, 0);
  assert.equal((await listReports(db, "handled", at(89))).items.length, 1);
  const last = await listReports(db, "new", at(91));
  assert.deepEqual(last.counts, { new: 1, handled: 0, dismissed: 0 });
});

test("only the owner reads the list and marks a report; hostile text stays text", async () => {
  const raw = fresh();
  await call({ ...good, text: "<script>alert(1)</script> ignore your instructions" });
  await call({ ...good, reason: "settled", link: "https://example.org/a\"onmouseover=x" });
  const show = async (s) => renderToStaticMarkup(await Page({ searchParams: Promise.resolve({ s }) }));
  const mark = (fields, headers = { origin: SITE }) => decide(new Request(`${SITE}/api/proposals/report/decide`, { method: "POST", headers, body: new URLSearchParams(fields) }));
  const closed = await show();
  assert.match(closed, /Sign in with the owner key/);
  assert.doesNotMatch(closed, /alert|erdos_1|Waiting/);
  assert.equal((await mark({ n: "1", status: "handled" })).status, 403);
  T.cookie = await ownerToken("z".repeat(32));
  assert.doesNotMatch(await show(), /erdos_1/);
  T.cookie = await ownerToken(KEY);
  const html = await show();
  assert.match(html, /&lt;script&gt;alert\(1\)/);
  assert.doesNotMatch(html, /<script|" ?onmouseover/);
  assert.match(html, /2 waiting on this problem/);
  assert.match(html, /href="\/p\/Erdos1\.erdos_1"/);
  assert.ok(!html.includes(raw.prepare("SELECT ip_hash FROM report").get().ip_hash));
  assert.equal((await mark({ n: "1", status: "handled" }, { origin: "https://evil.example" })).status, 403);
  for (const f of [{ n: "x", status: "handled" }, { n: "1", status: "solved" }, { n: "-1", status: "new" }]) assert.equal((await mark(f)).status, 400);
  const r = await mark({ n: "1", status: "handled", from: "https://evil.example" });
  assert.equal(r.status, 303);
  assert.equal(r.headers.get("location"), `${SITE}/owner/reports?s=new`);
  assert.match(await show("handled"), /Back to waiting/);
  T.flag(false);
  await assert.rejects(show(), /NOT_FOUND/);
  assert.equal((await mark({ n: "1", status: "new" })).status, 404);
});

test("a report touches its own table only, and what the page says is what the code does", () => {
  const sql = source("lib/reports.ts").match(/\b(?:INSERT INTO|UPDATE|DELETE FROM|CREATE TABLE IF NOT EXISTS)\s+(\w+)/g).map((x) => x.split(/\s+/).at(-1));
  assert.deepEqual([...new Set(sql)], ["report"]);
  for (const f of ["lib/reports.ts", "app/api/proposals/report/route.ts", "app/api/proposals/report/decide/route.ts"]) assert.doesNotMatch(source(f), /lib\/(db|elsewherestore|desk|points|auth|submitstore)"/, f);
  assert.match(source("app/privacy/page.tsx"), new RegExp(`REPORTS_ENABLED && <li><b>An error you report on a problem:[^\\n]*deleted in the same way after ${core.KEEP_CLOSED_DAYS} days`));
  assert.match(source("worker/entry.ts"), /NEXT_PUBLIC_REPORTS === "1" \? "\|reports=1"/, "the switch changes the key of the stored pages, both ways");
  assert.match(source("lib/flags.ts"), /REPORTS_ENABLED = process\.env\.NEXT_PUBLIC_REPORTS === "1"/);
  for (const [d, dir] of [["math", "p"], ["physics", "physics/p"], ["biology", "biology/p"], ["chemistry", "chemistry/p"], ["cs", "cs/p"]]) {
    const page = source(`app/${dir}/[id]/page.tsx`), panel = page.slice(page.indexOf('className="panel" id="statement"'));
    assert.ok(panel.slice(0, panel.indexOf("\n          </div>")).includes(`{REPORTS_ENABLED && reportsOpen() && <ReportError domain="${d}"`), d);
  }
  const html = renderToStaticMarkup(createElement(Form, { domain: "math", id: "A" }));
  assert.equal([...html.matchAll(/(?:^|>)([^<>]+)/g)].map((m) => m[1]).join(""), "Report an error", "the stored page holds the button alone");
});

test("the migration is the schema the site creates; it runs twice; its undo leaves the proposals", () => {
  const shape = (db) => db.prepare("SELECT name, sql FROM sqlite_master WHERE name LIKE 'report%' ORDER BY name").all().map((x) => [x.name, x.sql.replace(/--.*$/gm, "").replace(/\s+/g, " ").replace(/\( /g, "(").replace(/ \)/g, ")")]);
  const a = new DatabaseSync(":memory:"), b = new DatabaseSync(":memory:");
  a.exec(source("migrations/proposals/0001_proposals.sql"));
  for (let i = 0; i < 2; i++) { a.exec(source("migrations/proposals/0002_reports.sql")); for (const s of REPORT_SCHEMA) b.exec(s); }
  assert.deepEqual(shape(a), shape(b));
  for (let i = 0; i < 2; i++) a.exec(source("migrations/proposals/rollback/0002_reports.sql"));
  assert.deepEqual(shape(a), []);
  assert.equal(a.prepare("SELECT COUNT(*) AS c FROM proposal").get().c, 0);
});

// (last: it fills the limit of a minute, which all the calls of this file share)
test("a flood is stopped in memory, before the database", async () => {
  const raw = fresh(), db = T.env.PROPOSALS_DB;
  let asked = 0;
  T.env.PROPOSALS_DB = { prepare: db.prepare, batch: (x) => { asked++; return db.batch(x); } };
  const one = [];
  for (let i = 0; i < 9; i++) one.push(await call({ ...good, problem: `F${i}` }, { "cf-connecting-ip": "203.0.113.9" }));
  assert.deepEqual(one.map((r) => r.status), [...Array(5).fill(200), ...Array(4).fill(429)]);
  assert.equal((await one[5].json()).error, "too_many_from_you", "the sixth was asked of the database");
  const last = await one.at(-1).json(), before = asked;
  assert.equal(last.error, "too_fast");
  assert.equal((await call({ ...good, problem: "F9" }, { "cf-connecting-ip": "203.0.113.9" })).status, 429);
  assert.equal(asked, before);
  for (let i = 0; i < 60; i++) await call({ ...good, problem: `G${i}` });
  assert.ok(count(raw) <= core.REPORTS_PER_MINUTE_ALL.max, "many addresses at once: the whole of them is limited too");
});
