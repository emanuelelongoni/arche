// Brings a nightly copy of the accounts back into the database (README.md, "The nightly copy").
//
//   DATABASE_URL=… node scripts/bring-back.mjs 2026-12-31.jsonl.gz            says what it would do
//   DATABASE_URL=… node scripts/bring-back.mjs 2026-12-31.jsonl.gz --write    does it
//
// It only adds what is missing and changes no row that is there. All of it is done or none.
import { readFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { neon, neonConfig } from "@neondatabase/serverless";

const [file, ...flags] = process.argv.slice(2);
const stop = (why) => (console.error(why), process.exit(1));
if (!file || !process.env.DATABASE_URL) stop("It needs the name of the file, and DATABASE_URL.");
if (process.env.ARCHE_TEST_SQL) neonConfig.fetchEndpoint = process.env.ARCHE_TEST_SQL;

const lines = gunzipSync(readFileSync(file)).toString().trim().split("\n").map((l) => JSON.parse(l));
const [head, end] = [lines.shift(), lines.pop()];
if (head?.file !== "arche-nightly" || head.v !== 1) stop("This is not a nightly copy.");
const tables = { user: 'neon_auth."user"', study_readers: "study_readers", study_papers: "study_papers", study_reviews: "study_reviews", study_editors: "study_editors", study_editorial: "study_editorial" };
const rows = Object.fromEntries(Object.keys(tables).map((t) => [t, lines.filter((l) => l.table === t).map((l) => l.row)]));
if (!end?.end || Object.keys(tables).some((t) => (end.counts[t] ?? 0) !== rows[t].length)) stop("This copy broke off before its end. Take another night's.");

const db = neon(process.env.DATABASE_URL);
const count = async () => {
  const out = {};
  for (const [t, name] of Object.entries(tables)) out[t] = Number((await db.query(`select count(*) as n from ${name}`))[0].n);
  return out;
};
const before = await count();
console.log(`The copy of ${head.made} holds`, end.counts, "and the database", before);
if (!flags.includes("--write")) {
  console.log("Nothing was changed. Add --write to add what is missing.");
  process.exit();
}

// Whoever has signed up again since has a new name in the database. What was theirs goes there.
const now = new Map((await db.query('select id::text as id, email from neon_auth."user"')).map((u) => [u.email, u.id]));
const moved = new Map(rows.user.filter((u) => now.has(u.email) && now.get(u.email) !== u.id).map((u) => [u.id, now.get(u.email)]));
for (const t of ["study_readers", "study_papers", "study_reviews", "study_editorial"]) for (const r of rows[t]) r.reader = moved.get(r.reader) ?? r.reader;

// Browsers remember how far they have read. A new number for the life of an account tells them that it has
// gone back in time, and they then put what they hold together with what it holds (lib/study/store.ts, `anew`).
const life = Date.now();
const work = [];
for (const [t, name] of Object.entries(tables))
  // Who is an editor is not brought back: a tag may have been taken away since.
  if (t !== "study_editors") for (let i = 0; i < rows[t].length; ) {
    const some = [];
    for (let size = 0; i < rows[t].length && size < 4_000_000; i++) (some.push(rows[t][i]), (size += JSON.stringify(rows[t][i]).length));
    work.push(db.query(`insert into ${name} select * from json_populate_recordset(null::${name}, $1::json) on conflict do nothing`, [JSON.stringify(some)]));
  }
const readers = JSON.stringify([...new Set(rows.study_papers.map((p) => p.reader))]);
work.push(
  db.query(
    `update study_readers as r set life = $1::bigint, version = greatest(r.version, (select coalesce(max(version), 0) from study_papers as p where p.reader = r.reader))
     where reader in (select json_array_elements_text($2::json))`,
    [life, readers],
  ),
);
await db.transaction(work);
console.log("Now the database holds", await count());
