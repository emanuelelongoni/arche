import { gunzipSync, gzipSync } from "node:zlib";
import { exists, foreign, ready, reader, sql, staying } from "../../../lib/account/server";
import type { Question, Reply } from "../../../lib/account/papers";
import { readPaper, VERSION } from "../../../lib/study/backup";

export const maxDuration = 30;

/** Characters of records in one answer, and in one account. */
const ANSWER = 8_000_000;
const ROOM = 100_000_000;
const no = (status: number, why: string) => Response.json({ why }, { status, headers: { "cache-control": "no-store" } });

function questionOf(body: Buffer): Question | null {
  try {
    const q = JSON.parse(gunzipSync(body, { maxOutputLength: 48_000_000 }).toString()) as Question;
    const whole = (n: unknown) => Number.isSafeInteger(n) && (n as number) >= 0;
    if (typeof q.reader !== "string" || !whole(q.form) || !whole(q.since) || !whole(q.life ?? 0) || !Array.isArray(q.send) || q.send.length > 200) return null;
    if (new Set(q.send.map((s) => s.id)).size !== q.send.length) return null;
    return q.send.every((s) => typeof s.id === "string" && s.id.length <= 500 && whole(s.version)) ? q : null;
  } catch {
    return null;
  }
}

/** Keeps what the browser has written since the last time, and tells it what other devices have. */
export async function POST(request: Request) {
  if (foreign(request)) return no(403, "foreign");
  const who = await reader();
  if (!who) return no(401, "signin");
  const q = questionOf(Buffer.from(await request.arrayBuffer()));
  if (!q) return no(400, "unread");
  if (q.reader !== who.id) return no(409, "reader");
  if (q.form !== VERSION) return no(409, "old");

  const bad: string[] = [];
  const send: { id: string; version: number; body: string | null }[] = [];
  for (const { id, version, paper: raw } of q.send) {
    const read = raw === null ? null : readPaper(raw);
    if (read && (!read.paper || read.lost || read.paper.id !== id)) bad.push(id);
    else send.push({ id, version, body: read && JSON.stringify(read.paper) });
  }

  await ready();
  const db = sql();
  // Before anything is kept: this browser counts from a time that the account no longer knows.
  const life = ((await db`select life::float8 as life from study_readers where reader = ${who.id}`)[0]?.life as number | undefined) ?? 0;
  if (life !== (q.life ?? 0)) return Response.json({ why: "life", life }, { status: 409, headers: { "cache-control": "no-store" } });

  const adding = send.reduce((n, s) => n + (s.body?.length ?? 0), 0);
  if (adding) {
    const [{ size }] = await db`select coalesce(sum(size), 0)::float8 as size from study_papers where reader = ${who.id} and id <> all(${send.map((s) => s.id)})`;
    if (size + adding > ROOM) return no(413, "full");
  }
  // One writer at a time for each reader: the first statement holds their row until the end. Versions
  // therefore become visible in their order, and whoever has read up to one has missed none before it.
  const n = send.length;
  const [, there, ...rows] = await db.transaction([
    staying(who.id),
    db`insert into study_readers as r (reader, version) select ${who.id}, ${n}::bigint where ${exists(who.id)} on conflict (reader) do update set version = r.version + excluded.version returning reader`,
    ...send.map(
      (s, i) => db`
        insert into study_papers as p (reader, id, version, body, size)
        select reader, ${s.id}, version - ${n - 1 - i}::int, ${s.body}::json, ${s.body?.length ?? 0}::int from study_readers where reader = ${who.id}
        on conflict (reader, id) do update set version = excluded.version, body = excluded.body, size = excluded.size, stored = now()
        where p.version = ${s.version}::bigint
        returning id, version::float8 as version`,
    ),
    db`
      select id, version::float8 as version, body::text as body, last::float8 as last from (
        select id, version, body, size, sum(size) over (order by version) as upto, max(version) over () as last
        from study_papers where reader = ${who.id} and version > ${q.since}::bigint
      ) as news where upto - size <= ${ANSWER}::int order by version limit 1000`,
  ]);
  // The account was deleted after the sign-in check, or on another device.
  if (!there.length) return no(401, "signin");
  const news = rows.pop() as { id: string; version: number; body: string | null; last: number }[];
  const taken = rows.flat() as Reply["taken"];
  const own = new Map(taken.map((x) => [x.id, x.version]));
  const cursor = news.at(-1)?.version ?? q.since;
  const papers = news.filter((x) => own.get(x.id) !== x.version).map((x) => `{"id":${JSON.stringify(x.id)},"version":${x.version},"paper":${x.body ?? "null"}}`);
  const rest: Omit<Reply, "papers"> = { taken, bad, cursor, more: !!news.length && cursor < news[0].last };
  const text = `${JSON.stringify(rest).slice(0, -1)},"papers":[${papers.join()}]}`;
  // Packed by hand both ways, since the limits of the host count what goes over the line.
  return new Response(new Uint8Array(gzipSync(text)), { headers: { "content-type": "application/octet-stream", "cache-control": "no-store" } });
}

/** Throws away everything the account holds. The ids stay, without their contents, so that other devices hear of it. */
export async function DELETE(request: Request) {
  if (foreign(request)) return no(403, "foreign");
  const who = await reader();
  if (!who) return no(401, "signin");
  if (new URL(request.url).searchParams.get("reader") !== who.id) return no(409, "reader");
  await ready();
  const db = sql();
  await db.transaction([
    db`update study_readers set version = version + (select count(*) from study_papers where reader = ${who.id}) where reader = ${who.id}`,
    db`
      update study_papers as p set body = null, size = 0, stored = now(), version = r.version - o.place + 1
      from (select id, row_number() over (order by version desc) as place from study_papers where reader = ${who.id}) as o, study_readers as r
      where p.reader = ${who.id} and p.id = o.id and r.reader = ${who.id}`,
    // That there was a review is still counted for the daily limit.
    db`update study_reviews set exercise = null, source = null, remarks = null, outcome = null where reader = ${who.id}`,
  ]);
  return Response.json({ done: true });
}
