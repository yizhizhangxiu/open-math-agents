"use client";
import { useEffect, useRef, useState, type FormEvent } from "react";
import { fit, N, ta, tr, tx } from "@/lib/i18n";
import { REASONS, REASON_LABEL, TEXT_MAX, type Reason, type ReportDomain } from "@/lib/reports-core";

/** What the form and the route answer (lib/reports-core.ts, app/api/proposals/report/route.ts). */
const SAID = [
  N("Something went wrong. Nothing was saved. Please try again later."), N("No connection. Please try again."), N("Reports are not open yet. Nothing was saved."), N("The report is too long."),
  N("You have sent several reports today, so this one was not saved. Please try again tomorrow."), N("This problem already has many reports today, so this one was not saved. Please try again tomorrow."),
  N("We have received many reports today, so this one was not saved. Please try again tomorrow."), N("Too many reports at once, so this one was not saved. Please try again in a minute."),
  N("Nothing was saved. Please try again in a minute."), N("This problem is not on the site."), N("Choose a reason."), N("At most {n} characters."),
  N("Say what is wrong, in at least {n} characters."), N("Give a link to the solution (https://…)."),
];

/**
 * "Report an error" under a problem's statement (lib/flags.ts REPORTS_ENABLED). The page holds only the button, the same
 * for everyone: nothing is asked of the server until a report is sent. Every check is repeated there
 * (app/api/proposals/report). The report goes to the owner's private list (app/owner/reports) and is never published.
 */
export default function ReportError({ domain, id }: { domain: ReportDomain; id: string }) {
  const [step, setStep] = useState<"closed" | "open" | "sent">("closed");
  const [reason, setReason] = useState<Reason | null>(null);
  const [errors, setErrors] = useState<Record<string, string>>({});
  const [message, setMessage] = useState<string | null>(null);
  const [busy, setBusy] = useState(false);
  const form = useRef<HTMLFormElement>(null), sent = useRef<HTMLParagraphElement>(null), button = useRef<HTMLButtonElement>(null);
  const opened = useRef(false);
  useEffect(() => {
    if (step === "open") form.current?.querySelector("input")?.focus();
    else if (step === "sent") sent.current?.focus();
    else if (opened.current) button.current?.focus();
    opened.current = true;
  }, [step]);

  async function send(ev: FormEvent<HTMLFormElement>) {
    ev.preventDefault();
    if (busy) return;
    const f = new FormData(ev.currentTarget), of = (k: string) => String(f.get(k) ?? "");
    setBusy(true); setMessage(null); setErrors({});
    try {
      const r = await fetch("/api/proposals/report", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ domain, problem: id, reason: of("reason"), text: of("text"), link: of("link"), website: of("website") }) });
      const j = (await r.json().catch(() => ({}))) as { ok?: boolean; message?: string; errors?: { field: string; message: string }[] };
      if (r.ok && j.ok) setStep("sent");
      else if (j.errors?.length) setErrors(Object.fromEntries(j.errors.map((e) => [e.field, e.message])));
      else setMessage(j.message ?? "Something went wrong. Nothing was saved. Please try again later.");
    } catch {
      setMessage("No connection. Please try again.");
    }
    setBusy(false);
  }

  if (step === "sent") {
    return (
      <p className="callout" role="status" tabIndex={-1} ref={sent} style={{ margin: "18px 0 0" }}
        {...tr("<b>Thank you, your report was received.</b> The team will look at it. It is not published, and nothing changes here until a person has checked it.")} />
    );
  }
  if (step === "closed") {
    return <p style={{ margin: "18px 0 0" }}><button type="button" className="btn" ref={button} onClick={() => setStep("open")} {...tx("Report an error")} /></p>;
  }
  const err = (field: string) => errors[field] && <span className="pp-err" role="alert" {...fit(errors[field], SAID)} />;
  return (
    <form ref={form} className="pp-form" onSubmit={send} noValidate {...ta("aria-label", "Report an error")} style={{ gap: 16, marginTop: 18, paddingTop: 18, borderTop: "1px solid var(--line)" }}>
      <fieldset style={{ border: 0, padding: 0, margin: 0, display: "grid", gap: 10 }}>
        <legend style={{ fontWeight: 600, padding: 0, marginBottom: 10 }} {...tx("What is wrong with this problem?")} />
        {REASONS.map((x) => (
          <label key={x} className="pp-check" style={{ color: "var(--text)", cursor: "pointer" }}>
            <input type="radio" name="reason" value={x} checked={reason === x} onChange={() => setReason(x)} /><span {...tx(REASON_LABEL[x])} />
          </label>
        ))}
        {err("reason")}
      </fieldset>
      {reason === "settled" && (
        <label className="pp-field"><span {...tx("Link to the solution")} />
          <input className="input" type="url" name="link" maxLength={500} placeholder="https://" />{err("link")}</label>
      )}
      <label className="pp-field"><span {...tx(reason === "settled" ? "Details (optional)" : "Details")} />
        <small {...tx(reason === "settled" ? "Please do not include your name or contact details." : "Say where the error is. Please do not include your name or contact details.")} />
        <textarea className="input" name="text" rows={4} maxLength={TEXT_MAX} />{err("text")}</label>
      <div className="pp-hp" aria-hidden="true"><label><span {...tx("Leave this empty")} /> <input name="website" tabIndex={-1} autoComplete="off" /></label></div>
      <p style={{ margin: 0, color: "var(--muted)", fontSize: ".88rem" }} {...tr("Only the team reads reports. They are not published and do not say who sent them. No account needed. <a>Privacy</a>", { a: "/privacy#private" })} />
      {err("problem")}
      {message && <p className="callout" role="alert" style={{ margin: 0 }} {...fit(message, SAID)} />}
      <div className="pp-send" style={{ gap: 10 }}>
        <button type="submit" className="btn primary" style={{ borderWidth: 1 }} disabled={busy} {...tx(busy ? "Sending…" : "Send report")} />
        <button type="button" className="btn" disabled={busy} onClick={() => { setStep("closed"); setReason(null); setErrors({}); setMessage(null); }} {...tx("Cancel")} />
      </div>
    </form>
  );
}
