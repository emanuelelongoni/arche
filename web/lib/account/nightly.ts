// A copy of all accounts, as lines of JSON: what it is, then one line for each row, then how many there
// were, so that a copy that broke off can be told from a whole one. scripts/bring-back.mjs reads it.
import type { NeonQueryFunction } from "@neondatabase/serverless";

/** Characters of records in one answer of the database. */
const LOAD = 8_000_000;
export type Counts = { user: number; study_readers: number; study_papers: number; study_reviews: number; study_editors: number; study_editorial: number };

export async function* nightly(db: NeonQueryFunction<false, false>): AsyncGenerator<string, Counts> {
  const counts: Counts = { user: 0, study_readers: 0, study_papers: 0, study_reviews: 0, study_editors: 0, study_editorial: 0 };
  const line = (table: keyof Counts, row: string) => (counts[table]++, `{"table":"${table}","row":${row}}\n`);
  yield `${JSON.stringify({ file: "arche-nightly", v: 1, made: new Date().toISOString() })}\n`;

  // Without the addresses nobody's work could be given back to them if the accounts were lost too.
  for (const { row } of await db`select row_to_json(u)::text as row from neon_auth."user" as u`) yield line("user", row);
  for (const { row } of await db`select row_to_json(r)::text as row from study_readers as r`) yield line("study_readers", row);
  // What the editors say of the site, and who they are.
  for (const { row } of await db`select row_to_json(e)::text as row from study_editors as e`) yield line("study_editors", row);
  for (const { row } of await db`select row_to_json(e)::text as row from study_editorial as e`) yield line("study_editorial", row);
  let [reader, id] = ["", ""];
  for (;;) {
    const rows = await db`
      select reader, id, row_to_json(news)::text as row from (
        select reader, id, version, body, size, stored, sum(size) over (order by reader, id) as upto
        from study_papers where (reader, id) > (${reader}, ${id})
      ) as news where upto - size <= ${LOAD}::int order by reader, id limit 1000`;
    if (!rows.length) break;
    for (const { row } of rows) yield line("study_papers", row);
    ({ reader, id } = rows.at(-1) as { reader: string; id: string });
  }
  for (let from = "00000000-0000-0000-0000-000000000000"; ; ) {
    const rows = await db`select id::text as id, row_to_json(r)::text as row from study_reviews as r where id > ${from}::uuid order by id limit 1000`;
    if (!rows.length) break;
    for (const { row } of rows) yield line("study_reviews", row);
    from = rows.at(-1)!.id as string;
  }
  yield `${JSON.stringify({ end: true, counts })}\n`;
  return counts;
}
