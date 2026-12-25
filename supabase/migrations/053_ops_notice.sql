-- 053: the operations notice (lib/opsnotice.ts, docs/ops-notice.md). Needs 041_account_mail.sql.
--
-- What it adds: one function, oma_ops_mail, and its branch in oma_api. It finds the one account whose GitHub login has the id
-- given (the primary key of oma_identities: never two), and opens one message to its confirmed address, at most 4 in 24
-- hours. No address is stored again, no list can be given. Its messages are rows of oma_mails of kind 'alert' with an
-- account; those of oma_mail_room have none. That function is replaced by itself with this one condition added, so that a
-- notice does not hide the "most of today's emails are used" message.
-- No table is changed. Idempotent. Not applied: nothing is sent. (Running 041 again puts its oma_mail_room back: run 053 after it.)
begin;
set local lock_timeout = '3s';

do $chk$ begin
  if to_regclass('public.oma_mail_addresses') is null then raise exception '053 needs 041_account_mail.sql: apply it first'; end if;
end $chk$;

-- {"mail", "email", "github"}; {} no such account or no confirmed address; {"error": "limit"} 4 left in the last 24 hours.
create or replace function oma_ops_mail(p_github text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare a oma_mail_addresses; v_id uuid;
begin
  select m.* into a from oma_identities i join oma_mail_addresses m on m.account_id = i.account_id
    where i.provider = 'github' and i.subject = p_github and m.email is not null and m.confirmed_at is not null;
  if not found then return '{}'::json; end if;
  perform pg_advisory_xact_lock(hashtext('oma_mail_new'));
  if (select count(*) from oma_mails where kind = 'alert' and account_id is not null and created_at > now() - interval '24 hours' and state <> 'not_sent') >= 4 then
    return json_build_object('error', 'limit');
  end if;
  insert into oma_mails (kind, account_id, mailbox) values ('alert', a.account_id, a.mailbox) returning id into v_id;
  return json_build_object('mail', v_id, 'email', a.email, 'github', p_github);
end $$;

create or replace function oma_mail_room(p_day_max integer, p_mailbox text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare n integer; v_resets integer; v_high boolean; v_id uuid;
begin
  select coalesce(sum(c), 0), coalesce(sum(c) filter (where kind = 'reset'), 0), coalesce(bool_or(c >= oma_mail_share(kind, p_day_max) * 0.8), false) into n, v_resets, v_high
    from (select kind, count(*) c from oma_mails where created_at > now() - interval '24 hours' and state <> 'not_sent' and kind <> 'alert' group by kind) k;
  if v_high and p_mailbox is not null then
    perform pg_advisory_xact_lock(hashtext('oma_mail_new'));
    if not exists (select 1 from oma_mails where kind = 'alert' and account_id is null and created_at > now() - interval '24 hours') then
      insert into oma_mails (kind, mailbox) values ('alert', p_mailbox) returning id into v_id;
    end if;
  end if;
  return json_build_object('ok', v_resets < oma_mail_share('reset', p_day_max), 'used', n, 'high', v_high, 'alert', v_id);
end $$;

revoke all on function oma_ops_mail(text), oma_mail_room(integer, text) from public, anon, authenticated;
grant execute on function oma_ops_mail(text), oma_mail_room(integer, text) to service_role;

-- Extend the secret-gated dispatcher without replacing any of its branches (as 030, 041 and 046 do).
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'ops_mail' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'ops_mail' then
      return oma_ops_mail(a->>'github');
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
