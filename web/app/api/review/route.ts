import Anthropic from "@anthropic-ai/sdk";
import { foreign, reader, ready, sql } from "../../../lib/account/server";
import { exercise } from "../../../lib/review/exercise";
import { judge, LONGEST } from "../../../lib/review/judge";
import type { Refusal, Review, ReviewReply } from "../../../lib/study/review";

// A review can take a minute or two.
export const maxDuration = 300;
/** Reviews for one reader in 24 hours. */
const DAILY = 20;

const answer = (body: ReviewReply | object, status = 200) => Response.json(body, { status, headers: { "cache-control": "no-store" } });
const no = (status: number, why: Refusal) => answer({ why } satisfies ReviewReply, status);

/** Until the reviewer has been measured, only the readers whose addresses stand in REVIEW_READERS have it. */
const invited = (email: string) => (process.env.REVIEW_READERS ?? "").toLowerCase().split(/[\s,]+/).includes(email.toLowerCase());
const connected = () => !!process.env.ANTHROPIC_API_KEY;

type Row = Omit<Review, "id"> & { id: string };
const shown = ({ id, source, remarks, outcome, disputed }: Row): Review => ({ id, source, remarks, outcome, disputed });

export async function GET(request: Request) {
  const who = connected() ? await reader() : null;
  if (!who || !invited(who.email)) return answer({ open: false, review: null });
  await ready();
  const id = new URL(request.url).searchParams.get("exercise") ?? "";
  const rows = (await sql()`
    select id, source, remarks, outcome, disputed from study_reviews
    where reader = ${who.id} and exercise = ${id} and outcome is not null order by asked desc limit 1`) as Row[];
  return answer({ open: true, review: rows[0] ? shown(rows[0]) : null });
}

export async function POST(request: Request) {
  if (foreign(request)) return no(403, "unread");
  if (!connected()) return no(501, "not-connected");
  const who = await reader();
  if (!who) return no(401, "signin");
  if (!invited(who.email)) return no(403, "not-open");
  const asked = (await request.json().catch(() => null)) as { id?: unknown; source?: unknown } | null;
  if (typeof asked?.id !== "string" || typeof asked.source !== "string" || !asked.source.trim()) return no(400, "unread");
  const { id, source } = asked as { id: string; source: string };
  if (source.length > LONGEST) return no(413, "too-long");
  const x = exercise(id);
  if (!x) return no(404, "no-exercise");

  await ready();
  const db = sql();
  // Counted before the model is asked, and one at a time for each reader, so that nobody gets past the limit by asking twice at once.
  const [, made] = await db.transaction([
    db`select pg_advisory_xact_lock(hashtext(${`review ${who.id}`}))`,
    db`
      insert into study_reviews (reader, exercise, source) select ${who.id}, ${id}, ${source}
      where (select count(*) from study_reviews where reader = ${who.id} and asked > now() - interval '1 day') < ${DAILY}::int
      returning id`,
  ]);
  const row = (made as { id: string }[])[0];
  if (!row) return no(429, "limit");

  try {
    const said = await judge(new Anthropic({ timeout: 280_000, maxRetries: 1 }), x, source);
    if ("failed" in said) {
      console.error("review", said.failed);
      await db`update study_reviews set used = ${JSON.stringify(said.used)}::json where id = ${row.id}`;
      return no(502, "failed");
    }
    const { remarks, outcome, used } = said;
    // Not if the reader has deleted everything in the meantime.
    await db`update study_reviews set remarks = ${JSON.stringify(remarks)}::json, outcome = ${outcome}, used = ${JSON.stringify(used)}::json where id = ${row.id} and source is not null`;
    return answer({ review: { id: row.id, source, remarks, outcome, disputed: false } } satisfies ReviewReply);
  } catch (e) {
    // The status and the kind of error, and nothing of what was sent.
    console.error("review", e instanceof Anthropic.APIError ? `${e.status} ${e.type}` : e instanceof Error ? e.name : "unknown");
    return no(502, "failed");
  }
}

/** The reader says that a review is wrong. */
export async function PATCH(request: Request) {
  if (foreign(request)) return no(403, "unread");
  const who = await reader();
  if (!who) return no(401, "signin");
  await ready();
  const done = await sql()`update study_reviews set disputed = true where id::text = ${new URL(request.url).searchParams.get("review") ?? ""} and reader = ${who.id} returning id`;
  return done.length ? answer({ done: true }) : no(404, "unread");
}
