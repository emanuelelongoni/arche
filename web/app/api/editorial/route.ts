import { editor } from "../../../lib/account/editors";
import { exists, foreign, missing, reader, ready, sql, staying } from "../../../lib/account/server";
import { isPage, LONGEST, readComment, readStates, type Comment } from "../../../lib/editorial";

export const dynamic = "force-dynamic";

/** From one editor in 24 hours. More is a script that has gone astray. */
const DAILY = 500;
const say = (status: number, body: object) => Response.json(body, { status, headers: { "cache-control": "no-store" } });

/** Runs `f` for an editor. Everybody else hears that this is not for them, whether they are signed in or not. */
async function forEditors(request: Request, f: (who: NonNullable<Awaited<ReturnType<typeof editor>>>) => Promise<Response>) {
  if (request.method !== "GET" && foreign(request)) return say(403, { why: "foreign" });
  if (missing().length) return say(403, { why: "closed" });
  try {
    const who = await editor();
    if (who) return await f(who);
    // Somebody whose sign-in has run out may well be an editor.
    return (await reader()) ? say(403, { why: "closed" }) : say(401, { why: "signed out" });
  } catch (e) {
    // The kind of error, and nothing of what was written.
    console.error("editorial", e instanceof Error ? `${e.name} ${"code" in e ? e.code : ""}` : "unknown");
    return say(503, { why: "off" });
  }
}

/** The comments on one page, or all of them. Editors see one another's. */
export const GET = (request: Request) =>
  forEditors(request, async (who) => {
    const page = new URL(request.url).searchParams.get("page");
    if (page !== null && !isPage(page)) return say(400, { why: "unread" });
    const rows = await sql()`
      select c.id, c.page, c.title, c.spot, c.words, c.version, c.made as at, c.changed::text as changed, c.reply, c.replied, c.settled, c.handed, coalesce(u.email, '') as by, c.reader = ${who.id} as mine
      from study_editorial as c left join neon_auth."user" as u on u.id::text = c.reader
      where (${page}::text is null or c.page = ${page}) order by c.settled is not null, c.made desc limit 1000`;
    return say(200, { keeper: who.keeper, comments: (rows as Comment[]).reverse() });
  });

/**
 * Keeps a comment, or its new words. Only its own editor changes it, and then it is open again. What Claude said to it
 * stays, since the new words may be the answer. The same words once more, after Claude has spoken, insist.
 */
export const POST = (request: Request) =>
  forEditors(request, async (who) => {
    const raw = await request.text();
    if (raw.length > LONGEST * 6) return say(413, { why: "long" });
    let sent: unknown = null;
    try {
      sent = JSON.parse(raw);
    } catch {}
    const c = readComment(sent);
    if (!c) return say(400, { why: "unread" });
    await ready();
    const db = sql();
    const [, made] = await db.transaction([
      staying(who.id),
      db`
        insert into study_editorial as c (id, reader, page, title, spot, words, version)
        select ${c.id}::uuid, ${who.id}, ${c.page}, ${c.title}, ${c.spot && JSON.stringify(c.spot)}::json, ${c.words}, ${process.env.VERCEL_GIT_COMMIT_SHA ?? null}
        where ${exists(who.id)} and (exists (select 1 from study_editorial where id = ${c.id}::uuid) or (select count(*) from study_editorial where reader = ${who.id} and made > now() - interval '1 day') < ${DAILY}::int)
        on conflict (id) do update set words = excluded.words, changed = now(), handed = null, replied = null, settled = null
        where c.reader = excluded.reader and (c.words <> excluded.words or (c.replied is not null and c.settled is null))
        returning id`,
    ]);
    if (made.length) return say(200, { done: true });
    // The same words once more, after an answer that got lost, are kept already.
    const [same] = await db`select reader = ${who.id} as mine, words = ${c.words} as kept from study_editorial where id = ${c.id}::uuid`;
    if (same && !same.mine) return say(403, { why: "closed" });
    return same?.kept ? say(200, { done: true }) : say(429, { why: "often" });
  });

/** Settles a comment, reopens it (it is then new for Claude again), or notes that some were given to Claude. Any editor may. What was changed since they read it is left alone. */
export const PATCH = (request: Request) =>
  forEditors(request, async () => {
    const sent = (await request.json().catch(() => null)) as { comments?: unknown; settled?: unknown; handed?: unknown } | null;
    const meant = readStates(sent?.comments);
    if (!meant || (typeof sent!.settled !== "boolean" && sent!.handed !== true)) return say(400, { why: "unread" });
    const [ids, states] = [meant.map((c) => c.id), meant.map((c) => c.changed)];
    const done =
      typeof sent!.settled === "boolean"
        ? await sql()`
            update study_editorial as c set settled = case when ${sent!.settled}::boolean then now() end, handed = case when ${sent!.settled}::boolean then handed end,
              replied = case when ${sent!.settled}::boolean then replied end
            from unnest(${ids}::uuid[], ${states}::timestamptz[]) as m (id, changed) where c.id = m.id and c.changed = m.changed returning c.id`
        : await sql()`
            update study_editorial as c set handed = now(), replied = null
            from unnest(${ids}::uuid[], ${states}::timestamptz[]) as m (id, changed) where c.id = m.id and c.changed = m.changed returning c.id`;
    return say(done.length === meant.length ? 200 : 409, { done: done.length });
  });

/** Takes away a comment of one's own. */
export const DELETE = (request: Request) =>
  forEditors(request, async (who) => {
    const done = await sql()`delete from study_editorial where id::text = ${new URL(request.url).searchParams.get("id") ?? ""} and reader = ${who.id} returning id`;
    return say(done.length ? 200 : 404, { done: !!done.length });
  });
