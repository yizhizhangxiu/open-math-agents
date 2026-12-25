/**
 * The operations notice (docs/ops-notice.md): pure part, no I/O (tests/opsnotice.test.mjs). From the readings the cron
 * already stores (lib/opsstatus.ts) it decides whether something slowed down or stopped, and writes the one message.
 * lib/opsnotice.ts reads, stores and sends. The message is in French: its only reader asked for that.
 */
import { button, esc, page, type Message } from "@/lib/mailcore";
import type { Sample } from "@/lib/opsstatus-core";

const MIN = 60_000, HOUR = 60 * MIN, DAY = 24 * HOUR;

export const RULES = {
  /** Landings on main (pull requests and website files together) in 30 minutes: fewer is a trouble. */
  few: 100,
  /** Share lost against the average of the last 24 hours, seen by this many readings in a row: one hour. On an ordinary day
   *  30 minutes are often 30% under the average for a moment (website files land in groups). */
  fall: 0.3, fallReadings: 12,
  silentMs: 15 * MIN,
  diskMb: 6 * 1024,
  growth: 3000, growthMs: 3 * HOUR,
  /** Hours with data needed before there is a usual speed. */
  hours: 12,
  /** Readings in a row without any trouble before it is over: 15 minutes, so a value near a limit does not flap. */
  clear: 3,
  /** Messages in 24 hours (the database counts them too). */
  perDay: 4,
  night: [23, 7] as const,
} as const;

/** One reading. `pr` and `site` only ever go up: the landings counted so far. Null: that source could not be read. */
export type Reading = { at: number; pr: number | null; site: number | null; saved: number | null; disk: number | null; waitPr: number | null; waitSite: number | null };
export function readingOf(s: Sample): Reading {
  const m = s.merger;
  return { at: s.at, pr: m?.merged ?? null, site: s.site?.landed ?? null, saved: m?.savedAt ?? null, disk: m?.diskMb ?? null, waitPr: m?.waiting ?? null, waitSite: s.site?.waiting ?? null };
}

/** The usual landings in 30 minutes: the mean of the full hours recorded among the last 24; null with too few of them.
 *  Every recorded hour has a `wait_pr` or a `wait_site` counter; without a count of landings it had none. */
export function usual(rows: { bucket: string; k: string; n: number }[], now: number): number | null {
  const hours = new Map<string, number>(), seen = new Set<string>();
  const current = new Date(now).toISOString().slice(0, 13), first = new Date(now - DAY).toISOString().slice(0, 13);
  for (const r of rows) {
    const h = r.bucket.slice(2);
    if (!r.bucket.startsWith("h:") || h >= current || h < first) continue;
    if (r.k === "wait_pr" || r.k === "wait_site") seen.add(h);
    if (r.k === "pr" || r.k === "site") hours.set(h, (hours.get(h) ?? 0) + Number(r.n));
  }
  if (seen.size < RULES.hours) return null;
  return [...seen].reduce((a, h) => a + (hours.get(h) ?? 0), 0) / seen.size / 2;
}

/** The reading of about `ms` ago: the newest one at least that old, not more than 15 minutes older. */
function before(rs: Reading[], now: number, ms: number, has: (r: Reading) => boolean): Reading | null {
  return rs.findLast((r) => r.at <= now - ms && r.at >= now - ms - 15 * MIN && has(r)) ?? null;
}
/** What a counter gained in 30 minutes, null when it is not known (no reading then, or the count began again). */
function gained(rs: Reading[], k: "pr" | "site"): number | null {
  const last = rs.at(-1)!, old = last[k] === null ? null : before(rs, last.at, 30 * MIN, (r) => r[k] !== null);
  if (!old || last[k]! < old[k]!) return null;
  return Math.round((last[k]! - old[k]!) * 30 * MIN / (last.at - old.at));
}

export type Kind = "all" | "silent" | "few" | "fall" | "disk" | "queue";
/** In the order of what matters: the first one present is the subject of the message. */
const KINDS: Kind[] = ["all", "silent", "few", "fall", "disk", "queue"];
export type Facts = { pr: number | null; site: number | null; total: number | null; usual: number | null; saved: number | null; disk: number | null; waitPr: number | null; waitSite: number | null; growth: number | null };
export function factsOf(rs: Reading[], mean: number | null): Facts {
  const r = rs.at(-1)!, pr = gained(rs, "pr"), site = gained(rs, "site");
  const old = r.waitSite === null ? null : before(rs, r.at, RULES.growthMs, (x) => x.waitSite !== null);
  return { pr, site, total: pr === null || site === null ? null : pr + site, usual: mean, saved: r.saved, disk: r.disk, waitPr: r.waitPr, waitSite: r.waitSite,
    growth: old ? r.waitSite! - old.waitSite! : null };
}
/** Each rule: true, false, or null when what it needs was not read. Never a guess. */
export function judge(f: Facts, at: number): Record<Kind, boolean | null> {
  const silent = f.saved === null ? null : at - f.saved >= RULES.silentMs;
  // (nothing waiting anywhere is not a slowdown: there is nothing to land)
  const idle = f.waitPr === 0 && f.waitSite === 0;
  const slow = (x: boolean | null) => (idle ? false : x);
  return {
    all: slow(f.site === null || (f.pr === null && silent !== true) ? null : f.site === 0 && (f.pr === 0 || silent === true)),
    silent,
    few: slow(f.total === null ? null : f.total < RULES.few),
    fall: slow(f.total === null || f.usual === null ? null : f.total < f.usual * (1 - RULES.fall)),
    disk: f.disk === null ? null : f.disk < RULES.diskMb,
    queue: f.growth === null ? null : f.growth > RULES.growth,
  };
}

/** The hour in Paris, where the reader is. */
export const parisHour = (t: number) => Number(new Intl.DateTimeFormat("en-GB", { timeZone: "Europe/Paris", hour: "2-digit", hourCycle: "h23" }).format(t));
export const isNight = (t: number) => parisHour(t) >= RULES.night[0] || parisHour(t) < RULES.night[1];

/** The trouble now open. `told`: its start was sent; `toldAll`: also that everything had stopped. `usual`: the speed before
 *  it, kept for a day: the average of a slow day goes down with it, and that is no recovery. */
type Open = { since: number; usual: number | null; kinds: Kind[]; told: boolean; toldAll: boolean; clear: number; clearAt: number | null };
export type State = { readings: Reading[]; hits: Partial<Record<Kind, { n: number; since: number }>>; open: Open | null; sent: number[];
  /** Why the message could not leave, once logged: said once, not at every try. */ failed?: string };
export const EMPTY: State = { readings: [], hits: {}, open: null, sent: [] };
export type Notice = { what: "start" | "end"; kinds: Kind[]; since: number; end: number | null; facts: Facts };

/** One new reading: what is stored next, and the message to send, if any. The same reading twice changes nothing. */
export function step(s: State, r: Reading, mean: number | null, now: number): { state: State; notice: Notice | null } {
  if (r.at <= (s.readings.at(-1)?.at ?? 0)) return { state: s, notice: null };
  const readings = [...s.readings.filter((x) => x.at > r.at - RULES.growthMs - 20 * MIN), r].slice(-45);
  const kept = s.open && now - s.open.since < DAY ? s.open.usual : null;
  const facts = factsOf(readings, kept ?? mean), bad = judge(facts, r.at);
  const hits: State["hits"] = { ...s.hits };
  for (const k of KINDS) {
    if (bad[k] === false) delete hits[k];
    else if (bad[k]) hits[k] = { n: (hits[k]?.n ?? 0) + 1, since: hits[k]?.since ?? (k === "silent" ? facts.saved! : r.at) };
  }
  const active = KINDS.filter((k) => (hits[k]?.n ?? 0) >= (k === "fall" ? RULES.fallReadings : 1));
  const sent = s.sent.filter((t) => t > now - DAY);
  let open = s.open ? { ...s.open } : null, notice: Notice | null = null;

  if (active.length) {
    const since = Math.min(...active.map((k) => hits[k]!.since));
    open = open ? { ...open, kinds: KINDS.filter((k) => active.includes(k) || open!.kinds.includes(k)), clear: 0, clearAt: null }
      : { since, usual: facts.usual, kinds: active, told: false, toldAll: false, clear: 0, clearAt: null };
    const all = active.includes("all"), news = !open.told || (all && !open.toldAll);
    // One place a day is kept for the end of a trouble already told; that everything has stopped may take it.
    if (news && (all || !isNight(now)) && sent.length < RULES.perDay - (all ? 0 : 1)) {
      notice = { what: "start", kinds: active, since: open.told ? hits.all!.since : open.since, end: null, facts };
      open.told = true; open.toldAll ||= all; sent.push(now);
    }
  } else if (open) {
    // (over only when what was wrong has been read again: a source that stopped answering is not good news)
    if (!Object.keys(hits).length && open.kinds.every((k) => bad[k] === false)) { open.clear++; open.clearAt ??= r.at; }
    if (open.clear >= RULES.clear) {
      if (!open.told || sent.length >= RULES.perDay) open = null;
      else if (!isNight(now)) { notice = { what: "end", kinds: open.kinds, since: open.since, end: open.clearAt, facts }; open = null; sent.push(now); }
    }
  }
  return { state: { readings, hits, open, sent, ...(open && s.failed ? { failed: s.failed } : {}) }, notice };
}
/** The state to keep when the message did not leave: the reading counts, the message is decided again at the next one. */
export const unsent = (was: State, next: State, failed: string): State => ({ ...next, failed, open: was.open ?? (next.open && { ...next.open, told: false, toldAll: false }), sent: next.sent.slice(0, -1) });

// ---------------------------------------------------------------------------------------------------------------------
// The words.

const num = (x: number) => Math.round(x).toString().replace(/\B(?=(\d{3})+$)/g, "\u00a0");
const plural = (x: number, one: string) => `${num(x)} ${one}${Math.round(x) >= 2 ? "s" : ""}`;
const clock = (t: number, now: number) => {
  const part = (o: Intl.DateTimeFormatOptions, x: number) => new Intl.DateTimeFormat("fr-FR", { timeZone: "Europe/Paris", ...o }).format(x);
  const hm = part({ hour: "2-digit", minute: "2-digit", hourCycle: "h23" }, t).replace(":", "\u00a0h\u00a0"), day = (x: number) => part({ day: "numeric", month: "long" }, x);
  return day(t) === day(now) ? hm : `${hm} le ${day(t)}`;
};
const spell = (ms: number) => { const m = Math.max(1, Math.round(ms / MIN)); return m < 60 ? plural(m, "minute") : `${Math.floor(m / 60)}\u00a0h${m % 60 ? `\u00a0${String(m % 60).padStart(2, "0")}` : ""}`; };
const TITLE: Record<Kind, string> = {
  all: "Tout est arrêté", silent: "Le robot qui merge ne répond plus", few: "Peu de merges", fall: "Les merges ralentissent",
  disk: "Le disque du robot qui merge est presque plein", queue: "La file du site grossit vite",
};
const giga = (mb: number) => `${(mb / 1024).toFixed(1).replace(".", ",")}\u00a0Go`;

/** One line a trouble: what, compared with what. */
function lines(kinds: Kind[], f: Facts, now: number): string[] {
  const out: string[] = [], has = (k: Kind) => kinds.includes(k);
  if (has("all")) out.push("Aucun merge depuis 30 minutes, ni par les pull requests ni par le site.");
  if (has("silent") && f.saved !== null) out.push(`Le robot qui merge n'a rien écrit depuis ${clock(f.saved, now)}. D'habitude il écrit toutes les 2 minutes environ.`);
  if (f.total !== null && (has("few") || has("fall")) && !has("all")) out.push(`${plural(f.total, "merge")} en 30 minutes (${num(f.pr!)} par les pull requests, ${num(f.site!)} par le site).`);
  if (f.usual !== null && f.total !== null && (has("all") || has("few") || has("fall"))) {
    const less = Math.round((1 - f.total / f.usual) * 100);
    out.push(`D'habitude (moyenne sur 24 heures) : ${num(f.usual)} en 30 minutes${less > 0 ? `. C'est ${less}\u00a0% de moins` : ""}.`);
  } else if (has("few")) out.push(`Le seuil est de ${RULES.few} en 30 minutes.`);
  if (has("disk") && f.disk !== null) out.push(`Il reste ${giga(f.disk)} sur le disque du robot qui merge. Le seuil est de ${giga(RULES.diskMb)}.`);
  if (has("queue") && f.growth !== null) out.push(`${num(f.growth)} fichiers de plus dans la file du site en 3 heures. Le seuil est de ${num(RULES.growth)}.`);
  return out;
}
const queues = (f: Facts) => [f.waitPr === null ? null : `${plural(f.waitPr, "pull request")} à merger`, f.waitSite === null ? null : `${plural(f.waitSite, "fichier")} dans la file du site`].filter(Boolean).join(", ");

export function noticeText(n: Notice, base: string, now: number): Message {
  const url = `${base}/live/status`, over = n.what === "end", f = n.facts;
  const title = over ? "Le problème est terminé" : TITLE[n.kinds[0]];
  const what = over ? [`Ce qui n'allait pas : ${n.kinds.map((k) => `${TITLE[k][0].toLowerCase()}${TITLE[k].slice(1)}`).join(", ")}.`,
    ...(f.total === null ? [] : [`Maintenant : ${plural(f.total, "merge")} en 30 minutes${f.usual === null ? "" : `. D'habitude (moyenne sur 24 heures) : ${num(f.usual)}`}.`])] : lines(n.kinds, f, now);
  const when = over ? `De ${clock(n.since, now)} à ${clock(n.end ?? now, now)}, soit ${spell((n.end ?? now) - n.since)}.` : `Depuis ${clock(n.since, now)} (heure de Paris).`;
  const wait = queues(f) ? `En attente : ${queues(f)}.` : "";
  const foot = `Message automatique, envoyé à vous seul. ${RULES.perDay} par jour au plus, et rien entre 23\u00a0h et 7\u00a0h sauf si tout est arrêté.`;
  const row = (label: string, body: string[]) => `<tr><td style="padding:12px 0;border-top:1px solid #e5e5e5"><div style="font:600 13px/1.4 Arial,sans-serif;color:#6b6b6b">${label}</div>${body.map((l) => `<div style="margin-top:4px;font:400 16px/1.5 Arial,sans-serif;color:#000000">${esc(l)}</div>`).join("")}</td></tr>`;
  return {
    kind: "alert", subject: `Left to Solve : ${title[0].toLowerCase()}${title.slice(1)}`, headers: {},
    text: `${title}\n\n${what.join("\n")}\n\n${when}\n${wait ? `${wait}\n` : ""}\nL'état du site : ${url}\n\n--\n${foot}\n`,
    html: page(title, what[0] ?? title, `<table role="presentation" width="100%" cellpadding="0" cellspacing="0">${row("Quoi", what)}${row(over ? "Durée" : "Depuis quand", [when])}${wait ? row("En attente", [`${queues(f)}.`]) : ""}</table>${button(url, "Voir l'état du site")}`,
      `<p style="margin:0 0 8px;font:400 13px/1.5 Arial,sans-serif;color:#6b6b6b">${foot}</p>`, "fr"),
  };
}
