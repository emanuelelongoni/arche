import { agent } from "../../../../lib/account/agents";
import { missing, ready, sql } from "../../../../lib/account/server";
import { readAnswers } from "../../../../lib/editorial";

export const dynamic = "force-dynamic";
const say = (status: number, body: object) => Response.json(body, { status, headers: { "cache-control": "no-store" } });

async function forAgents(request: Request, f: () => Promise<Response>) {
  if (!agent(request) || missing().length) return say(403, { why: "closed" });
  try {
    await ready();
    return await f();
  } catch (e) {
    // The kind of error, and nothing of what was written.
    console.error("editorial work", e instanceof Error ? `${e.name} ${"code" in e ? e.code : ""}` : "unknown");
    return say(503, { why: "off" });
  }
}

/** The open comments, the oldest first. Not who wrote them, and nothing else of any reader. */
export const GET = (request: Request) =>
  forAgents(request, async () => {
    // `changed` as text, because a date in JavaScript would lose its last digits and never match again.
    const comments = await sql()`
      select id, page, title, spot, words, version, made as at, changed::text as changed, handed, reply, replied
      from study_editorial where settled is null order by made limit 1000`;
    return say(200, { comments });
  });

/**
 * Takes comments, or answers them. Each names the state in which it was read: if its editor has changed it since, nothing
 * happens to it and it is not among the `done`, so that no new words are settled unread.
 */
export const POST = (request: Request) =>
  forAgents(request, async () => {
    const answers = readAnswers(await request.json().catch(() => null));
    if (!answers) return say(400, { why: "unread" });
    const db = sql();
    const rows = await db.transaction(
      answers.map((a) => db`
        update study_editorial set handed = now(), reply = coalesce(${a.reply}::text, reply),
          replied = case when ${a.reply}::text is not null then now() end, settled = case when ${a.settles}::boolean then now() end
        where id = ${a.id}::uuid and changed = ${a.changed}::timestamptz and settled is null returning id`),
    );
    return say(200, { done: rows.flat().map((r) => (r as { id: string }).id) });
  });
