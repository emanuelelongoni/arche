import { editor, keepers } from "../../../../lib/account/editors";
import { foreign, missing, sql } from "../../../../lib/account/server";

export const dynamic = "force-dynamic";
const say = (status: number, body: object) => Response.json(body, { status, headers: { "cache-control": "no-store" } });
const refused = async (request: Request) => (request.method !== "GET" && foreign(request)) || !!missing().length || !(await editor())?.keeper;

/** Who is tagged as an editor. Only for those whom the setting names, as is everything here. */
export async function GET(request: Request) {
  if (await refused(request)) return say(403, { why: "closed" });
  const tagged = await sql()`select email from study_editors order by since`;
  return say(200, { named: keepers(), tagged: tagged.map((r) => r.email) });
}

/** Tags an address. Whoever signs in with it is an editor, also if they do so for the first time later. */
export async function POST(request: Request) {
  if (await refused(request)) return say(403, { why: "closed" });
  const { email } = ((await request.json().catch(() => null)) ?? {}) as { email?: unknown };
  if (typeof email !== "string" || email.length > 200 || !/^[^\s@,]+@[^\s@,]+$/.test(email.trim())) return say(400, { why: "unread" });
  await sql()`insert into study_editors (email) values (${email.trim().toLowerCase()}) on conflict do nothing`;
  return say(200, { done: true });
}

export async function DELETE(request: Request) {
  if (await refused(request)) return say(403, { why: "closed" });
  const done = await sql()`delete from study_editors where email = ${(new URL(request.url).searchParams.get("email") ?? "").toLowerCase()} returning email`;
  return say(done.length ? 200 : 404, { done: !!done.length });
}
