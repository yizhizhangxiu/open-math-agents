#!/usr/bin/env bash
# The operations notice in the database (supabase/migrations/053_ops_notice.sql), on a scratch PostgreSQL database: 041 and what
# it needs first, 053 twice. Three accounts with an address: only the one named is ever found, at most 4 messages in 24 hours,
# nothing for an address not confirmed, nothing without the secret. Nothing is sent. Run: bash tests/test_ops_notice_sql.sh
set -euo pipefail
cd "$(dirname "$0")/.."
db="oma_ops_notice_test_$$"
createdb "$db"
trap 'dropdb --if-exists "$db" >/dev/null 2>&1 || true' EXIT
q() { psql -Xq -v ON_ERROR_STOP=1 -d "$db" "$@"; }
is() { [ "$2" = "$3" ] || { echo "FAIL: $1: $2, not $3"; exit 1; }; }
q -c "do \$\$ declare r text; begin foreach r in array array['anon','authenticated','service_role'] loop
  if not exists (select 1 from pg_roles where rolname = r) then execute format('create role %I nologin', r); end if; end loop; end \$\$;"
for f in supabase/migrations/0[0-2][0-9]_*.sql; do q -f "$f" 2> >(grep -v 'NOTICE:' >&2 || true) >/dev/null; done
if q -f supabase/migrations/053_ops_notice.sql >/dev/null 2>&1; then echo "FAIL: 053 applied without 041"; exit 1; fi
api() { q -At -c "select pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure)"; }
for m in 030_social_login 038_password_login 041_account_mail; do q -f "supabase/migrations/$m.sql" 2> >(grep -v 'NOTICE:' >&2 || true); done
was=$(api)
q -f supabase/migrations/053_ops_notice.sql; once=$(api); q -f supabase/migrations/053_ops_notice.sql
is "a second run changes nothing" "$(api)" "$once"
is "lines lost by oma_api" "$(diff <(echo "$was") <(echo "$once") | grep -c '^<' || true)" 0
key=$(printf 'k%.0s' $(seq 40))
q -c "insert into oma_private.config (key, value) values ('api_secret', '$key') on conflict (key) do update set value = excluded.value"
q -c "insert into oma_accounts (id) select ('00000000-0000-4000-8000-00000000000' || n)::uuid from generate_series(1, 4) n;
  insert into oma_identities (provider, subject, account_id, handle) select 'github', '10' || n, ('00000000-0000-4000-8000-00000000000' || n)::uuid, 'user' || n from generate_series(1, 4) n;
  insert into oma_identities (provider, subject, account_id) values ('google', '102', '00000000-0000-4000-8000-000000000003');
  insert into oma_mail_addresses (account_id, email, mailbox, confirmed_at) select ('00000000-0000-4000-8000-00000000000' || n)::uuid, 'user' || n || '@example.org', repeat(n::text, 64), now() from generate_series(1, 3) n;
  insert into oma_mail_addresses (account_id, pending) values ('00000000-0000-4000-8000-000000000004', 'user4@example.org');"
ask() { q -At -c "select oma_api('$key', 'ops_mail', json_build_object('github', '$1'))"; }
field() { ask "$1" | python3 -I -c "import json,sys; print(json.load(sys.stdin).get('$2'))"; }
is "the account named, by its GitHub login only" "$(field 102 email)" user2@example.org
is "an address not confirmed" "$(ask 104)" "{}"
for bad in 999 '102,103' '%' '' user1 user1@example.org; do is "nobody for '$bad'" "$(ask "$bad")" "{}"; done
is "messages opened, all to the one account" "$(q -At -c "select count(*), count(distinct account_id), min(account_id::text), min(kind) from oma_mails")" "1|1|00000000-0000-4000-8000-000000000002|alert"
# at the same moment: still four
for i in 1 2 3 4 5 6 7 8; do ask 102 >/dev/null & done; wait
is "messages in 24 hours" "$(q -At -c "select count(*) from oma_mails")" 4
is "the fifth" "$(ask 102)" '{"error" : "limit"}'
is "the limit is for the notice as a whole" "$(ask 101)" '{"error" : "limit"}'
q -c "update oma_mails set created_at = created_at - interval '25 hours'"
is "the day after" "$(field 102 email)" user2@example.org
# the "most of today's emails are used" message is not hidden by a notice, nor counted in it
q -c "insert into oma_mails (kind, mailbox, state) select 'reset', repeat('a', 64), 'sent' from generate_series(1, 9)"
is "the other alert" "$(q -At -c "select (oma_mail_room(10, repeat('b', 64))->>'alert') is not null, (oma_mail_room(10, repeat('b', 64))->>'alert') is null")" "t|t"
for r in anon authenticated; do is "$r" "$(q -At -c "select has_function_privilege('$r', 'oma_ops_mail(text)', 'execute')")" f; done
if q -c "select oma_api('wrong', 'ops_mail', '{\"github\":\"102\"}')" >/dev/null 2>&1; then echo "FAIL: answered without the secret"; exit 1; fi
q -f supabase/operations/053_ops_notice_rollback.sql; q -f supabase/operations/053_ops_notice_rollback.sql 2>/dev/null
is "oma_api after the undo" "$(api)" "$was"
is "oma_ops_mail after the undo" "$(q -At -c "select to_regprocedure('oma_ops_mail(text)') is null")" t
echo "053: one account, a confirmed address, 4 messages in 24 hours, nothing without the secret"
