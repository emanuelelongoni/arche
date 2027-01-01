import { createHmac } from "node:crypto";
import { foreign, missing, reader, ready, sql } from "../../../lib/account/server";
import { invited } from "../../../lib/review/open";

/** From one sender, and from all together, in one day. */
const EACH = 20;
const ALL = 500;
const LONGEST = 4000;
const say = (status: number, body: object) => Response.json(body, { status, headers: { "cache-control": "no-store" } });

/** Whoever sends too much is known again on the same day, and by nobody on the next: the key has the day in it, and only the server can make it. */
const senderOf = (r: Request) =>
  createHmac("sha256", `${process.env.DATABASE_URL} ${new Date().toISOString().slice(0, 10)}`)
    .update(r.headers.get("x-forwarded-for")?.split(",")[0].trim() ?? "")
    .digest("hex")
    .slice(0, 24);

/** Somebody has found a mistake. No account is needed, and none is noted. */
export async function POST(request: Request) {
  if (foreign(request)) return say(403, { why: "foreign" });
  if (missing().length) return say(501, { why: "off" });
  const raw = await request.text();
  if (raw.length > 20_000) return say(413, { why: "long" });
  let said = { page: "", quote: "", said: "" };
  try {
    said = { ...said, ...(JSON.parse(raw) as object) };
  } catch {}
  if (![said.page, said.quote, said.said].every((x) => typeof x === "string" && !x.includes("\0")) || !/^\/(?![/\\])/.test(said.page) || !said.said.trim()) return say(400, { why: "unread" });
  if (said.said.length > LONGEST || said.quote.length > LONGEST || said.page.length > 500) return say(413, { why: "long" });
  try {
    await ready();
    const db = sql();
    const sender = senderOf(request);
    const [, , made] = await db.transaction([
      db`select pg_advisory_xact_lock(7382)`,
      db`update study_reports set sender = null where sender is not null and sent < date_trunc('day', now() at time zone 'utc') at time zone 'utc'`,
      db`
        insert into study_reports (page, quote, said, sender) select ${said.page}, ${said.quote}, ${said.said}, ${sender}
        where (select count(*) from study_reports where sender = ${sender}) < ${EACH}::int
          and (select count(*) from study_reports where sender is not null) < ${ALL}::int
        returning id`,
    ]);
    return made.length ? say(200, { done: true }) : say(429, { why: "often" });
  } catch (e) {
    console.error("report", e instanceof Error ? e.name : "unknown");
    return say(503, { why: "off" });
  }
}

const allowed = async () => {
  const who = await reader();
  return !!who && invited(who.email);
};
/** The reports still open, for those who look after the site. */
export async function GET() {
  if (!(await allowed())) return say(403, { why: "closed" });
  await ready();
  return say(200, { reports: await sql()`select id, sent, page, quote, said from study_reports where not done order by sent limit 200` });
}
/** One of them is dealt with. */
export async function PATCH(request: Request) {
  if (foreign(request) || !(await allowed())) return say(403, { why: "closed" });
  await ready();
  const done = await sql()`update study_reports set done = true where id::text = ${new URL(request.url).searchParams.get("id") ?? ""} returning id`;
  return say(done.length ? 200 : 404, { done: !!done.length });
}
