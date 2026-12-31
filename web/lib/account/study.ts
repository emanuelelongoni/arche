import "server-only";
// What `my_study` tells an assistant, from what the account holds. It only reads.
import { told, type Reviewed } from "../mcp/study";
import { readPaper } from "../study/backup";
import type { Paper } from "../study/store";
import { ready, sql } from "./server";

/** Of the pages and whiteboards only the last ones are looked at, and none with very much drawn on it. */
const LATEST = 40;
const HEAVY = 1_500_000;

export async function studyOf(reader: string): Promise<string> {
  await ready();
  const db = sql();
  const [done, written, reviews] = await db.transaction(
    [
      // All answers, not only those that a browser keeps at hand.
      db`select body::text as body from study_papers where reader = ${reader} and body is not null and id like 'done:%'`,
      // Pages with nothing but comments and highlights are not told, and take no place from the others.
      db`select body::text as body from study_papers where reader = ${reader} and body is not null and id not like 'done:%' and size < ${HEAVY}::int
        and (id not like 'page:%'
          or exists (select 1 from json_array_elements(body->'things') t where t->>'type' <> 'mark')
          or exists (select 1 from json_array_elements(body->'strokes') s where s->>'tool' <> 'marker'))
        order by version desc limit ${LATEST}::int`,
      // What the reader called wrong is not held against them.
      db`
        select exercise, outcome, remarks, extract(epoch from asked)::float8 * 1000 as asked from study_reviews
        where reader = ${reader} and exercise is not null and outcome is not null and not disputed order by asked desc limit 20`,
    ],
    { readOnly: true },
  );
  const papers = [...done, ...written].flatMap(({ body }): Paper[] => {
    const { paper } = readPaper(JSON.parse(body as string));
    return paper ? [paper] : [];
  });
  return told(papers, Date.now(), reviews as Reviewed[]);
}
