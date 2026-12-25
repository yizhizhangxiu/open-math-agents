// The operations notice (lib/opsnotice-core.ts, lib/opsnotice.ts, opsNotice in lib/mailcore.ts; docs/ops-notice.md): made-up
// histories, and that one account only can ever be written to. Nothing is sent. The database's part: tests/test_ops_notice_sql.sh.
// Run: node --experimental-strip-types --no-warnings --test tests/opsnotice.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";

const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = new Proxy({}, { get: (_, k) => globalThis.__env?.[k] });",
  "@/lib/db": "export const deskOnline = true; export const deskRpc = () => { throw new Error('not for a notice'); }; export const deskAside = (fn, a) => globalThis.__rpc(fn, a);",
  "@/lib/site": "export const SITE = 'https://site.test';",
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    return next(s.startsWith("@/lib/") ? new URL(`../lib/${s.slice(6)}.ts`, import.meta.url).href : s, c);
  },
  load(u, c, next) { return u.startsWith("stub:") ? { format: "module", source: STUBS[u.slice(5)], shortCircuit: true } : next(u, c); },
});
const core = await import("../lib/opsnotice-core.ts");
const ops = await import("../lib/opsstatus-core.ts");
const { mailConfig, mailer } = await import("../lib/mailcore.ts");
const { runOpsNotice } = await import("../lib/opsnotice.ts");
const source = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");

const MIN = 60_000, NOON = Date.parse("2026-12-24T11:00:00Z"); // 12:00 in Paris
/** Plays readings every five minutes from `start`: `f(minute)` changes what is normal. Returns the messages. */
function play(start, minutes, f, mean = 300, state = core.EMPTY) {
  let pr = 1000, site = 5000, waitSite = 25000;
  const out = [];
  for (let m = 0; m <= minutes; m += 5) {
    const at = start + m * MIN, o = f(m) ?? {};
    pr += o.pr ?? 28; site += o.site ?? 22; waitSite += o.grow ?? -10;
    const r = { at, pr, site, saved: at - (o.silent ?? 1) * MIN, disk: o.disk ?? 11000, waitPr: o.waitPr ?? 40, waitSite: o.waitSite ?? waitSite, ...o.raw };
    const x = core.step(state, r, mean, at + MIN);
    state = x.state;
    if (x.notice) out.push({ m, ...x.notice, mail: core.noticeText(x.notice, "https://site.test", at + MIN) });
  }
  out.state = state;
  return out;
}
const what = (l) => l.map((n) => `${n.what}:${n.kinds.join("+")}`);

test("normal: nothing; and the same reading twice changes nothing", () => {
  const l = play(NOON, 9 * 60, () => ({}));
  assert.deepEqual(what(l), []);
  const last = l.state.readings.at(-1);
  assert.equal(core.step(l.state, last, 300, last.at).state, l.state);
  assert.ok(l.state.readings.length <= 45);
});

test("a slowdown: one message after one hour under the limit, one when it is over", () => {
  const l = play(NOON, 6 * 60, (m) => (m >= 60 && m < 180 ? { pr: 12, site: 10 } : {}));
  assert.deepEqual(what(l), ["start:fall", "end:fall"]);
  assert.ok(l[0].m > 60 && l[0].m <= 135, `${l[0].m}`);
  assert.equal(l[0].kinds[0], "fall");
  assert.match(l[0].mail.subject, /^Left to Solve : les merges ralentissent$/);
  assert.match(l[0].mail.text, /D'habitude \(moyenne sur 24 heures\) : 300 en 30 minutes\. C'est \d\d\u00a0% de moins/);
  assert.match(l[0].mail.text, /Depuis 13\u00a0h\u00a0\d\d \(heure de Paris\)/);
  assert.match(l[0].mail.text, /https:\/\/site\.test\/live\/status/);
  assert.match(l[1].mail.text, /^Le problème est terminé\n[^]*De 13\u00a0h\u00a0\d\d à 15\u00a0h\u00a0\d\d, soit /);
  // one low reading alone is not a fall
  const s = (total) => core.judge({ pr: total, site: 0, total, usual: 300, saved: NOON, disk: 9000, waitPr: 1, waitSite: 1, growth: 0 }, NOON);
  assert.deepEqual([s(209).fall, s(210).fall, s(99).few, s(100).few], [true, false, true, false]);
  const one = play(NOON, 180, (m) => (m === 60 ? { pr: 0, site: 0 } : m === 65 ? { pr: 60, site: 60 } : {}), 330);
  assert.deepEqual(what(one), []);
});

test("a long slowdown does not end because the average went down with it", () => {
  let state = core.EMPTY, pr = 0, site = 0;
  const got = [];
  for (let m = 0; m <= 8 * 60; m += 5) {
    const slow = m >= 60; pr += slow ? 16 : 28; site += slow ? 14 : 22;
    const at = NOON + m * MIN, r = { at, pr, site, saved: at, disk: 11000, waitPr: 40, waitSite: 25000 };
    const x = core.step(state, r, slow ? 300 - m / 4 : 300, at); state = x.state;
    if (x.notice) got.push(x.notice.what);
  }
  assert.deepEqual(got, ["start"]);
});

test("each other rule, with its limit", () => {
  const silent = play(NOON, 180, (m) => (m >= 60 && m < 100 ? { silent: m - 58 } : {}));
  assert.deepEqual(what(silent), ["start:silent", "end:silent"]);
  assert.match(silent[0].mail.text, /Le robot qui merge n'a rien écrit depuis 12\u00a0h\u00a058/);
  const disk = play(NOON, 180, (m) => (m >= 60 && m < 100 ? { disk: 5700 } : {}));
  assert.deepEqual(what(disk), ["start:disk", "end:disk"]);
  assert.match(disk[0].mail.text, /Il reste 5,6\u00a0Go .* Le seuil est de 6,0\u00a0Go/);
  const queue = play(NOON, 240, (m) => (m >= 60 ? { grow: 120 } : {}));
  assert.deepEqual(what(queue), ["start:queue"]);
  assert.match(queue[0].mail.text, /3\u00a0\d\d\d fichiers de plus/);
  assert.deepEqual(what(play(NOON, 240, () => ({ grow: 80 }))), [], "3 hours at this pace: under 3,000");
  assert.deepEqual(what(play(NOON, 180, () => ({ pr: 4, site: 4 }), null)), ["start:few"], "no usual speed known yet");
  assert.deepEqual(what(play(NOON, 180, () => ({ pr: 0, site: 0, waitPr: 0, waitSite: 0 }))), [], "nothing waits: nothing to land");
});

test("everything stopped during another trouble is told too", () => {
  const l = play(NOON, 200, (m) => (m < 30 ? {} : m < 90 ? { disk: 5000 } : { disk: 5000, pr: 0, site: 0 }));
  assert.deepEqual(l.map((n) => n.kinds[0]), ["disk", "all"]);
  assert.equal(l[1].mail.subject, "Left to Solve : tout est arrêté");
});

test("flapping: one trouble while it comes and goes within 15 minutes, never more than 4 messages in 24 hours", () => {
  assert.deepEqual(what(play(NOON, 6 * 60, (m) => (m >= 60 && m % 10 === 0 ? { disk: 5000 } : {}))), ["start:disk"]);
  const l = play(Date.parse("2026-12-24T06:30:00Z"), 14 * 60, (m) => (m >= 60 && m % 60 < 20 ? { disk: 5000 } : {}));
  assert.deepEqual(what(l), ["start:disk", "end:disk", "start:disk", "end:disk"], "then silence, and no start without its end");
  const stop = play(l.state.readings.at(-1).at + 5 * MIN, 60, () => ({ pr: 0, site: 0 }), 300, l.state);
  assert.deepEqual(what(stop), [], "not even for a stop");
});

test("missing data starts nothing and ends nothing", () => {
  const none = { pr: null, site: null, saved: null, disk: null, waitPr: null, waitSite: null };
  assert.deepEqual(what(play(NOON, 300, () => ({ raw: none }))), []);
  assert.deepEqual(what(play(NOON, 300, (m) => (m < 40 ? {} : m < 60 ? { disk: 5000 } : { raw: none }))), ["start:disk"], "not over: nobody knows");
  assert.deepEqual(what(play(NOON, 25, () => ({ pr: 0, site: 0 }))), [], "not yet 30 minutes of readings");
  assert.deepEqual(what(play(NOON, 60, (m) => (m < 45 ? {} : { raw: { pr: 3, site: 2 } }))), [], "a count that began again is not a fall");
  assert.equal(core.usual([{ bucket: "h:2026-12-24T09", k: "pr", n: 300 }], NOON), null);
  const rows = Array.from({ length: 14 }, (_, i) => `h:2026-12-2${i < 4 ? 3 : 4}T${String((20 + i) % 24).padStart(2, "0")}`)
    .flatMap((bucket, i) => [{ bucket, k: "wait_pr", n: 9 }, ...(i ? [{ bucket, k: "pr", n: 280 }, { bucket, k: "site", n: 140 }] : [])]);
  assert.equal(core.usual(rows, Date.parse("2026-12-24T10:30:00Z")), 420 * 13 / 14 / 2, "an hour without a landing counts as none");
});

test("night in Paris: only a full stop; the rest waits for 07:00, and what came and went is not told", () => {
  assert.deepEqual(["21:59", "22:00", "05:59", "06:00"].map((h) => core.isNight(Date.parse(`2026-12-24T${h}:00Z`))), [false, true, true, false]);
  assert.equal(core.isNight(Date.parse("2026-07-24T05:00:00Z")), false, "summer time");
  const eve = Date.parse("2026-12-24T21:30:00Z"); // 22:30 in Paris
  assert.deepEqual(what(play(eve, 5 * 60, (m) => (m >= 60 && m < 120 ? { disk: 5000 } : {}))), []);
  const kept = play(eve, 9 * 60, (m) => (m >= 60 ? { disk: 5000 } : {}));
  assert.deepEqual(what(kept), ["start:disk"]);
  assert.equal(core.parisHour(kept[0].mail && eve + kept[0].m * MIN + MIN), 7);
  assert.match(kept[0].mail.text, /Depuis 23\u00a0h\u00a030 le 24 décembre/);
  const stop = play(eve, 10 * 60, (m) => (m >= 60 && m < 180 ? { pr: 0, site: 0 } : {}));
  assert.deepEqual(what(stop).map((x) => x.split(":")[0]), ["start", "end"]);
  assert.ok(stop[0].m < 120 && stop[0].kinds[0] === "all", "told in the night");
  assert.equal(core.parisHour(eve + stop[1].m * MIN + MIN), 7, "its end can wait");
});

test("the merger's disk line, and a count of merges that only goes up", () => {
  assert.equal(ops.diskFree("16:44:24 disk use: free 5696MB; base/.git 1409MB\n16:50:22 review disk: 5710 MB free, checkout budget 43\nmerger: deferring"), 5710);
  assert.equal(ops.diskFree("nothing"), null);
  assert.match(source("lib/opsstatus.ts"), /merged = \(known\?\.n \?\? 0\) \+ times\.length/);
});

// ---------------------------------------------------------------------------------------------------------------------
// One recipient.

const ON = { MAIL_ENABLED: "1", MAIL_FROM: "notifications@mail.example.org" };
const MAIL = { kind: "alert", subject: "s", text: "t", html: "h", headers: {} };
const post = async (github, answer, env = ON, only = "only@example.org") => {
  const sent = [], asked = [], logs = [];
  const why = await mailer({ cfg: mailConfig(env), log: (e) => logs.push(e), send: async (m) => { sent.push(m); return {}; },
    db: async (fn, a) => { asked.push([fn, a]); if (fn !== "ops_mail") return { ok: true }; if (answer instanceof Error) throw answer; return typeof answer === "function" ? answer(a) : answer; } }).opsNotice(github, only, MAIL);
  return { why, sent, asked, logs };
};
const one = (a) => ({ mail: "m1", email: "only@example.org", github: a.github });

test("one message to one address, that of the account named by the setting", async () => {
  const r = await post("12345", one);
  assert.equal(r.why, null);
  assert.deepEqual(r.asked, [["ops_mail", { github: "12345" }], ["mail_done", { mail: "m1", outcome: "sent", code: null }]]);
  assert.equal(r.sent.length, 1);
  assert.equal(r.sent[0].to, "only@example.org");
  assert.deepEqual(Object.keys(r.sent[0]).sort(), ["from", "headers", "html", "subject", "text", "to"], "no cc, no bcc");
  assert.deepEqual(r.logs, []);
});

test("a list, another account or no confirmed address: nothing is sent", async () => {
  for (const bad of [undefined, null, "", "0", " 12", "1,2", "1 2", "1\n2", "name", "a@example.org", ["1", "2"], 12, "9".repeat(21)]) {
    const r = await post(bad, one);
    assert.deepEqual([r.why, r.sent, r.asked], ["no_recipient", [], []], String(bad));
  }
  for (const answer of [null, {}, [], [{ mail: "m1", email: "a@example.org", github: "12345" }], { mail: "m1", email: "a@example.org", github: "999" }, { mail: "m1", email: "a@example.org" },
    { mail: "m1", email: "a@example.org,b@example.org", github: "12345" }, { mail: "m1", email: ["a@example.org", "b@example.org"], github: "12345" }, { mail: "m1", email: null, github: "12345" }, { email: "a@example.org", github: "12345" }]) {
    const r = await post("12345", answer);
    assert.deepEqual([r.why, r.sent], ["no_recipient", []], JSON.stringify(answer));
  }
  assert.equal((await post("12345", { error: "limit" })).why, "limit");
  assert.equal((await post("12345", new Error("a@example.org"))).why, "unavailable");
  const off = await post("12345", one, { ...ON, MAIL_ENABLED: "links" });
  assert.deepEqual([off.why, off.asked], ["mail_off", []]);
});

test("the wrong id, or an address changed on the account: nobody is written to", async () => {
  const r = await post("12346", (a) => ({ mail: "m2", email: "someone@example.org", github: a.github }));
  assert.deepEqual([r.why, r.sent, r.logs], ["other_address", [], []]);
  assert.deepEqual(r.asked[1], ["mail_done", { mail: "m2", outcome: "not_sent", code: null }], "not counted among the four");
  for (const only of [undefined, "", "only", "only@example.org,someone@example.org", ["only@example.org"]]) {
    const x = await post("12345", one, ON, only ?? null);
    assert.deepEqual([x.why, x.sent, x.asked], ["no_recipient", [], []], String(only));
  }
  assert.equal((await post("12345", one, ON, " Only@Example.org ")).sent.length, 1);
});

test("the code has no other way out, no address and no name", () => {
  const step = source("lib/opsnotice.ts"), rules = source("lib/opsnotice-core.ts"), sql = source("supabase/migrations/053_ops_notice.sql");
  assert.equal([...step.matchAll(/sendOpsNotice\(/g)].length, 1);
  assert.doesNotMatch(step + rules, /fetch\(|EMAIL|WEBHOOK|\bto:|[\w.-]+@[\w-]+\.[a-z]{2,}/);
  assert.doesNotMatch(sql + source("docs/ops-notice.md"), /[\w.-]+@[\w-]+\.[a-z]{2,}/);
  assert.match(sql, /i\.provider = 'github' and i\.subject = p_github/);
  assert.equal([...source("lib/accountmail.ts").matchAll(/\.opsNotice\(/g)].length, 1);
  assert.match(source("lib/accountmail.ts"), /\.opsNotice\(OPS_NOTICE_GITHUB_ID, OPS_NOTICE_EMAIL, m\)/);
  assert.doesNotMatch(source("cloudflare.config.ts"), /OPS_NOTICE_(GITHUB_ID|EMAIL):/);
});

test("the step of the cron: off by default, once a reading, one message, tried again when it could not leave", async () => {
  const db = new DatabaseSync(":memory:");
  db.exec("CREATE TABLE ops_counts (bucket TEXT, k TEXT, n INTEGER, PRIMARY KEY (bucket, k)); CREATE TABLE ops_state (k TEXT PRIMARY KEY, v TEXT NOT NULL)");
  let reads = 0;
  const SUBMISSIONS = { prepare: (q) => ({ bind: (...v) => ({ all: async () => { reads++; return { results: db.prepare(q).all(...v) }; }, first: async () => db.prepare(q).get(...v) ?? null, run: async () => db.prepare(q).run(...v) }) }) };
  const mail = [], logs = [], real = console.error; console.error = (e) => logs.push(e);
  let confirmed = false;
  globalThis.__rpc = async (fn, a) => (fn === "ops_mail" ? (confirmed ? one(a) : {}) : { ok: true });
  globalThis.__env = { SUBMISSIONS, ...ON, EMAIL: { send: async (m) => { mail.push(m); return {}; } }, OPS_SAMPLES: "1", OPS_NOTICE_GITHUB_ID: "12345", OPS_NOTICE_EMAIL: "only@example.org" };
  const at = (m) => NOON + m * MIN;
  const tick = async (m, disk) => {
    const t = at(m), s = { at: t, merger: { savedAt: t, waiting: 5, merged: 100 + m * 6, diskMb: disk }, site: { landed: 100 + m * 4, waiting: 9 } };
    db.prepare("INSERT INTO ops_state VALUES ('latest', ?) ON CONFLICT (k) DO UPDATE SET v = excluded.v").run(JSON.stringify(s));
    for (let i = 0; i < 5; i++) await runOpsNotice(t + i * MIN);
  };
  try {
    await tick(0, 5000);
    globalThis.__env.OPS_NOTICE = "0"; await tick(5, 5000);
    assert.equal(reads, 0, "off: nothing is read");
    globalThis.__env.OPS_NOTICE = "1";
    await tick(10, 11000); await tick(15, 5000); await tick(20, 5000);
    assert.equal(reads, 6, "one minute in five");
    assert.deepEqual([mail.length, logs], [0, [{ event: "ops_notice_not_sent", why: "no_recipient" }]], "no confirmed address: one neutral line");
    confirmed = true;
    await tick(25, 5000); await tick(30, 5000);
    await Promise.all([runOpsNotice(at(31)), runOpsNotice(at(31))]);
    assert.equal(mail.length, 1);
    for (const m of [35, 40, 45, 50]) await tick(m, 11000);
    assert.deepEqual(mail.map((m) => [m.to, m.subject]), [["only@example.org", "Left to Solve : le disque du robot qui merge est presque plein"], ["only@example.org", "Left to Solve : le problème est terminé"]]);
    await runOpsNotice(at(91));
    assert.equal(mail.length, 2, "an old sample says nothing about now");
    assert.doesNotMatch(JSON.stringify(logs) + db.prepare("SELECT v FROM ops_state WHERE k = 'notice'").get().v, /@|12345/);
  } finally { console.error = real; }
});
