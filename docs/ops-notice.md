# The operations notice

One email to one person when landing on main or the site's queue slows down or stops, and one when it is over. Nobody else gets
it: it is not a list, not a setting of accounts, and not the Discord message of `docs/ops-status.md`. The message is in French.

- **Decides:** `lib/opsnotice-core.ts` (rules, texts), from the samples of `docs/ops-status.md`.
- **Runs:** `lib/opsnotice.ts`, one step of the Worker's cron, a minute after each sample. It reads two rows and about a hundred counters
  of `ops_state` and `ops_counts`, and keeps its last three hours and a half of readings in `ops_state` under `notice`. No request to GitHub.
- **Sends:** `opsNotice` in `lib/mailcore.ts`, through the site's own email settings (`docs/account-mail.md`).
- **Finds the address:** `oma_ops_mail` in `supabase/migrations/053_ops_notice.sql`.

| Setting | Where | Meaning |
|---|---|---|
| `OPS_NOTICE` | `cloudflare.config.ts` | `"1"` turns it on; anything else, or nothing: off |
| `OPS_NOTICE_GITHUB_ID` | Worker secret | the numeric id of a GitHub login linked to a site account. Never in a file |
| `OPS_NOTICE_EMAIL` | Worker secret | the confirmed address of that account. Any other address found: nothing is sent. Never in a file |

`OPS_SAMPLES` and `MAIL_ENABLED` must be `"1"` too.

## Rules

| Trouble | Limit |
|---|---|
| Few landings | fewer than 100 in 30 minutes, pull requests and website files together |
| A fall | more than 30% under the average of the last 24 hours, at twelve readings (one hour) in a row (12 hours of data needed) |
| The merger is silent | it saved nothing for 15 minutes |
| Its disk | under 6 GB (6,144 MiB) free |
| The site's queue | more than 3,000 files longer than 3 hours before |
| Everything has stopped | nothing landed for 30 minutes by either route, or none by the site while the merger is silent |

With nothing waiting on either side, the first two and the last do not apply. A source that could not be read starts nothing and
ends nothing. A trouble is over after three readings (15 minutes) without any; until then, more troubles belong to the same one,
except "everything has stopped", which is told even so. While it lasts, for a day at most, the average is the one from before it.

At most 4 messages in 24 hours, counted here and in the database. The fourth is kept for an end, or for "everything has stopped".
From 23:00 to 07:00 in Paris only "everything has stopped" is sent; what is still wrong, or over, at 07:00 is told then.

## One recipient

The address is looked up at each message: the confirmed address of the account linked to that GitHub login. The id is the key of
`oma_identities`, so it names one account or none; a list, a name or an address in the setting is refused. The database gives the id
back with the address and the Worker compares, then compares the address with `OPS_NOTICE_EMAIL`: a wrong id, or an address changed on the
account, reaches nobody (`other_address` in the log) until the secret is changed too. No confirmed address: nothing is sent, and the log gets one line, `ops_notice_not_sent`, with
a reason and no name. The address is in no log and no second table.

## Not covered

Nothing measures the site's errors or slow pages in a place this step can read. If the Worker, its database or the account
database is down, or no sample is taken, no message can leave.

Tests: `node --experimental-strip-types --no-warnings --test tests/opsnotice.test.mjs`, and `bash tests/test_ops_notice_sql.sh` (PostgreSQL). Undo: `supabase/operations/053_ops_notice_rollback.sql`.
