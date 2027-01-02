import Anthropic from "@anthropic-ai/sdk";
import { exists, foreign, reader, ready, sql, staying } from "../../../lib/account/server";
import { fits } from "../../../lib/handwriting/page";
import { sizeOf, transcribe } from "../../../lib/handwriting/transcribe";
import { connected, invited } from "../../../lib/review/open";
import type { ReadReply } from "../../../lib/study/handwriting";
import type { Refusal } from "../../../lib/study/review";

export const maxDuration = 180;
/** Readings for one reader in 24 hours. */
const DAILY = 40;
const PICTURES = 6;
const ROWS = 150;
/** Characters of all pictures together. The host takes no more than 4.5 MB. */
const LOAD = 4_000_000;

const answer = (body: ReadReply, status = 200) => Response.json(body, { status, headers: { "cache-control": "no-store" } });
const no = (status: number, why: Refusal) => answer({ why }, status);

/** Reads handwriting. The pictures are passed on and not kept. */
export async function POST(request: Request) {
  if (foreign(request)) return no(403, "unread");
  if (!connected()) return no(501, "not-connected");
  const who = await reader();
  if (!who) return no(401, "signin");
  if (!invited(who.email)) return no(403, "not-open");
  const asked = (await request.json().catch(() => null)) as { pictures?: unknown; rows?: unknown } | null;
  const { pictures, rows } = asked ?? {};
  if (!Array.isArray(pictures) || !pictures.length || !pictures.every((p) => typeof p === "string") || !Number.isInteger(rows) || (rows as number) < 1) return no(400, "unread");
  if (pictures.length > PICTURES || (rows as number) > ROWS || pictures.join("").length > LOAD) return no(413, "too-long");
  if (!pictures.every((p) => fits(...(sizeOf(p) ?? [Infinity, Infinity])))) return no(400, "unread");

  await ready();
  const db = sql();
  const [, , made] = await db.transaction([
    staying(who.id),
    db`select pg_advisory_xact_lock(hashtext(${`handwriting ${who.id}`}))`,
    db`
      insert into study_handwriting (reader) select ${who.id}
      where ${exists(who.id)} and (select count(*) from study_handwriting where reader = ${who.id} and asked > now() - interval '1 day') < ${DAILY}::int
      returning id`,
  ]);
  const row = (made as { id: string }[])[0];
  if (!row) return no(429, "limit");

  try {
    const said = await transcribe(new Anthropic({ timeout: 160_000, maxRetries: 1 }), pictures, rows as number);
    await db`update study_handwriting set used = ${JSON.stringify(said.used)}::json where id = ${row.id}`;
    if ("lines" in said) return answer({ lines: said.lines });
    console.error("handwriting", said.failed);
  } catch (e) {
    // The status and the kind of error, and nothing of what was sent.
    console.error("handwriting", e instanceof Anthropic.APIError ? `${e.status} ${e.type}` : e instanceof Error ? e.name : "unknown");
  }
  return no(502, "failed");
}
