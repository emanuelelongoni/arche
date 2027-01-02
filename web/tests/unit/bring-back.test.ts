import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, beforeEach, test } from "node:test";
import { gzipSync } from "node:zlib";
import { PGlite } from "@electric-sql/pglite";
import { nightly } from "../../lib/account/nightly.ts";
import { prepareRecovery, type Evidence } from "../../scripts/recovery.ts";

const now = Date.now();
const made = new Date(now - 60_000).toISOString();
const createdAt = "2024-01-01T00:00:00.123456+00:00";
const a = "reader-canary-a", b = "reader-canary-b";
const id = "board:ink-canary";
const user = (id: string) => ({ id, createdAt, email: `${id}@example.invalid`, emailVerified: true, name: "name-canary" });
const reader = (reader: string) => ({ reader, version: 3, life: 7 });
const paper = (reader: string, title: string) => {
  const body = { v: 1, id, title, strokes: [{ id: "ink-canary", at: "", tool: "pen", ink: "ink", size: 2, pts: [[1, 2, 0.5]] }], things: [], made: 1, changed: 2 };
  return { reader, id, version: 2, body, size: JSON.stringify(body).length, stored: made };
};
const first = paper(a, "first-canary"), second = paper(b, "other-canary");
const review = { id: "22222222-2222-4222-8222-222222222222", reader: a, asked: made, exercise: "exercise", source: "answer-canary", outcome: "none", remarks: [], disputed: false, used: null };
const header = { file: "arche-nightly", v: 1, made };
const tables = {
  user: [user(a), user(b)], study_readers: [reader(a), reader(b)],
  study_papers: [{ ...first, upto: first.size }, { ...second, upto: first.size + second.size }], study_reviews: [review],
};
function lines(data = tables) {
  const rows = Object.entries(data).flatMap(([table, items]) => items.map((row) => ({ table, row })));
  const counts = Object.fromEntries(Object.entries(data).map(([table, items]) => [table, items.length]));
  return [header, ...rows, { end: true, counts }].map((x) => JSON.stringify(x) + "\n");
}
// As emitted by the route, including concatenated gzip members.
const copy = Buffer.concat([gzipSync(lines()[0]), gzipSync(lines().slice(1).join(""))]);
const digest = createHash("sha256").update(copy).digest("hex");
// Independently known losses. No discovery from the archive or from absent rows.
const loss = (reader: string) => ({ reader, createdAt, life: 7, head: 5, id, version: 2 });
const current = (): Evidence => ({ digest, captured: now - 50_000, through: Date.now() - 1000, expires: Date.now() + 60_000, losses: [loss(a), loss(b)] });
let evidence: Evidence | null;

// No connection string, network client or inherited database settings. One disposable Postgres.
const db = await PGlite.create();
const stage = { db, evidence: async () => evidence };
after(() => db.close());
await db.exec(`
  create schema neon_auth;
  create table neon_auth."user" (id text primary key, email text unique, "createdAt" timestamptz);
  create table study_readers (reader text primary key, version bigint not null, life bigint not null);
  create table study_papers (reader text references study_readers on delete cascade, id text, version bigint not null,
    body json, size int not null, stored timestamptz not null, primary key (reader, id));
  create table study_reviews (id uuid primary key, reader text, source text);
  create table study_assistants (reader text, client text);
`);
const rows = async (q: string) => (await db.query(q, [], { rowMode: "array" })).rows;
const state = () => rows("select r.reader, r.version, r.life, p.version, p.body->>'title' from study_readers r left join study_papers p on p.reader = r.reader order by r.reader, p.id");
beforeEach(async () => {
  evidence = current();
  await db.exec(`
    truncate neon_auth."user", study_readers, study_papers, study_reviews, study_assistants;
    insert into neon_auth."user" values ('${a}', 'changed@example.invalid', '${createdAt}'), ('${b}', '${user(b).email}', '${createdAt}');
    insert into study_readers values ('${a}', 5, 7), ('${b}', 5, 7);
  `);
});

test("two readers with the same paper key recover only their own work, even after an address change", async () => {
  await db.exec(`
    update neon_auth."user" set email = '${user(a).email}' where id = '${b}';
    insert into study_assistants values ('${a}', 'revoked'), ('${b}', 'kept');
    delete from study_assistants where reader = '${a}';
    insert into study_reviews values ('${review.id}', '${a}', null);
  `);
  const before = await state();
  const plan = await prepareRecovery(copy, stage);
  assert.equal(plan.summary.recoverable, 2);
  assert.equal(plan.summary.quarantined.reviews, 1);
  assert.doesNotMatch(JSON.stringify(plan), /canary|@|22222222/);
  assert.deepEqual(await state(), before);
  assert.equal(await plan.apply(), 2);
  const restored = await state();
  assert.deepEqual(restored, [[a, 6, 7, 6, first.body.title], [b, 6, 7, 6, second.body.title]]);
  assert.deepEqual(await rows("select id, body, size, stored from study_papers order by reader"),
    [first, second].map((p) => [p.id, p.body, p.size, new Date(p.stored)]));
  assert.deepEqual(await rows("select email from neon_auth.\"user\" order by id"), [["changed@example.invalid"], [user(a).email]]);
  assert.deepEqual(await rows("select * from study_assistants"), [[b, "kept"]]);
  assert.deepEqual(await rows("select * from study_reviews"), [[review.id, a, null]]);
  assert.equal(await plan.apply(), 0);
  const again = await prepareRecovery(copy, stage);
  assert.equal(again.summary.recoverable, 0);
  assert.equal(await again.apply(), 0);
  assert.deepEqual(await state(), restored);
});

test("the v1 exporter crosses a page of erasures and only confirmed losses get new versions", async (t) => {
  await db.exec(`
    update study_readers set version = 1002 where reader = '${a}';
    insert into study_papers select '${a}', 'board:gone-' || n, n, null, 0, now() from generate_series(1,1000) n;
  `);
  const losses = [1001, 1002].map((version) => ({ ...loss(a), head: 1002, version, id: `board:written-${version}` }));
  for (const { id, version } of losses) {
    const body = JSON.stringify({ ...first.body, id });
    await db.sql`insert into study_papers values (${a}, ${id}, ${version}, ${body}::json, ${body.length}, now())`;
  }
  // The exporter uses just the tagged query part of the driver, here backed entirely by PGlite.
  const sql = async (parts: TemplateStringsArray, ...values: string[]) => (await db.sql(parts, ...values)).rows;
  const bytes = gzipSync((await Array.fromAsync(nightly(sql as Parameters<typeof nightly>[0]))).join(""));
  const captured = Date.now();
  const digest = createHash("sha256").update(bytes).digest("hex");
  await db.exec("delete from study_papers where version in (1001, 1002)");
  t.mock.method(Date, "now", () => captured + 100);
  evidence = { digest, captured, through: captured + 50, expires: captured + 1000, losses };
  const plan = await prepareRecovery(bytes, stage);
  assert.equal(plan.summary.quarantined.papers, 1000);
  assert.equal(await plan.apply(), 2);
  assert.deepEqual(await rows("select count(*) from study_papers where body is null"), [[1000]]);
  assert.deepEqual(await rows("select version from study_papers where body is not null order by id"), [[1003], [1004]]);
});

test("a new holder of the old address, a deleted account and a missing reader cannot inherit", async () => {
  await db.exec(`
    delete from neon_auth."user" where id = '${a}';
    insert into neon_auth."user" values ('new-owner', '${user(a).email}', '${createdAt}');
    insert into study_readers values ('new-owner', 5, 7);
    delete from study_readers where reader = '${b}';
  `);
  const before = await state();
  const plan = await prepareRecovery(copy, stage);
  assert.equal(plan.summary.quarantined.papers, 2);
  assert.equal(await plan.apply(), 0);
  assert.deepEqual(await state(), before);
  assert.deepEqual(await rows('select id from neon_auth."user" order by id'), [["new-owner"], [b]]);
});

test("a different account creation instant, sync life or uncertain version blocks only that reader", async () => {
  await db.exec(`update neon_auth."user" set "createdAt" = "createdAt" + interval '1 microsecond' where id = '${a}'`);
  assert.equal((await prepareRecovery(copy, stage)).summary.recoverable, 1);
  await db.exec(`update study_readers set life = 8 where reader = '${b}'`);
  assert.equal((await prepareRecovery(copy, stage)).summary.recoverable, 0);
  await db.exec(`update study_readers set life = 7, version = 1 where reader = '${b}'`);
  evidence!.losses[1].head = 1;
  assert.equal((await prepareRecovery(copy, stage)).summary.recoverable, 0);
});

test("a tombstone and newer writing win even over an approval, without waking stale offline copies", async () => {
  await db.exec(`insert into study_papers values ('${a}', '${id}', 4, null, 0, now()), ('${b}', '${id}', 5, '{"title":"new"}', 15, now())`);
  const before = await state();
  const plan = await prepareRecovery(copy, stage);
  assert.equal(plan.summary.recoverable, 0);
  assert.equal(await plan.apply(), 0);
  assert.deepEqual(await state(), before);
});

test("only explicit losses covered through a current freeze of these exact bytes qualify", async () => {
  const before = await state();
  for (const bad of [null, { losses: [] }, { captured: now - 61_000 }, { through: now - 55_000 }, { through: now + 60_000 }, { expires: now - 1 },
    { expires: now + 86_400_000 }, { digest: "0".repeat(64) }, { losses: [loss(a), loss(a)] },
    { losses: [loss(a), { ...loss(a), id: "board:else", head: 4 }] },
    { losses: [{ ...loss(a), version: 1 }, { ...loss(b), head: 4 }] }]) {
    evidence = bad && { ...current(), ...bad };
    const plan = await prepareRecovery(copy, stage);
    assert.equal(plan.summary.quarantined.papers, 2);
    assert.equal(await plan.apply(), 0);
  }
  assert.deepEqual(await state(), before);
  evidence = { ...current(), losses: [loss(b)] };
  assert.equal(await (await prepareRecovery(copy, stage)).apply(), 1);
  assert.deepEqual(await state(), [[a, 5, 7, null, null], [b, 6, 7, 6, second.body.title]]);
});

test("changes between preview and apply abort the entire plan, including loss of evidence", async () => {
  for (const change of [
    () => db.exec(`delete from neon_auth."user" where id = '${b}'`),
    () => db.exec(`update study_readers set version = version + 1 where reader = '${b}'`),
    () => db.exec(`update neon_auth."user" set email = email where id = '${b}'`),
    () => db.exec(`insert into study_papers values ('${b}', '${id}', 5, null, 0, now())`),
    () => { evidence = null; },
  ]) {
    const plan = await prepareRecovery(copy, stage);
    assert.equal(plan.summary.recoverable, 2);
    await change();
    const before = await state();
    await assert.rejects(plan.apply());
    assert.deepEqual(await state(), before);
    evidence = current();
    await db.exec(`delete from study_papers; update study_readers set version = 5; insert into neon_auth."user" values ('${b}', '${user(b).email}', '${createdAt}') on conflict do nothing`);
  }
});

test("a failure during the second insertion rolls back the first paper and both cursors, then retry succeeds", async () => {
  await db.exec(`alter table study_papers add constraint payload_canary check (reader <> '${b}')`);
  const before = await state();
  const plan = await prepareRecovery(copy, stage);
  await assert.rejects(plan.apply(), (error) => !/canary|@|insert into/i.test(String(error)));
  assert.deepEqual(await state(), before);
  await db.exec("alter table study_papers drop constraint payload_canary");
  assert.equal(await (await prepareRecovery(copy, stage)).apply(), 2);
});

test("losing the freeze before commit rolls back every pending row", async () => {
  const before = await state();
  let asked = 0;
  const plan = await prepareRecovery(copy, { db, evidence: async () => ++asked === 3 ? null : evidence });
  assert.equal(plan.summary.recoverable, 2);
  await assert.rejects(plan.apply(), /interrupted/);
  assert.deepEqual(await state(), before);
});

test("a fresh proof cannot extend retention, authorise modified bytes or override capacity", async () => {
  const expired = gzipSync(lines().join("").replaceAll(made, new Date(now - 30 * 86_400_000).toISOString()));
  evidence = { ...current(), digest: createHash("sha256").update(expired).digest("hex") };
  assert.equal((await prepareRecovery(expired, stage)).summary.recoverable, 0);
  evidence = current();
  const altered = gzipSync(lines().join("").replace("first-canary", "wrong-canary"));
  assert.equal((await prepareRecovery(altered, stage)).summary.recoverable, 0);
  await db.exec(`insert into study_papers values ('${a}', 'board:full', 5, '{}', 100000000, now());
                 update study_readers set version = 9007199254740991 where reader = '${b}'`);
  evidence.losses[1].head = Number.MAX_SAFE_INTEGER;
  assert.equal((await prepareRecovery(copy, stage)).summary.recoverable, 0);
});

test("the entire copy must validate before even asking the destination or authority", async () => {
  const full = lines().join("");
  const damaged = [
    full.slice(0, -1), full + lines()[0], lines().slice(0, -1).join(""), full.replace('"v":1', '"v":2'),
    full.replace('"v":1', '"v":0,"v":1'), full.replace('"end":true', '"end":1'), full.replace('"study_papers":2', '"study_papers":1'),
    full.replace(made, "not-a-date"), full.replace('"reader-canary-a"', '""'), full.replace('"createdAt"', '"absent"'),
    full.replace('"reader":"reader-canary-a"', '"reader":"unknown"'), full.replace('"life":7', '"life":9007199254740992'),
    full.replace('"version":3', '"version":1'), full.replace('"version":2', '"version":0'), full.replace('"version":2', '"version":1.5'),
    full.replace('"size":' + first.size, '"size":0'), full.replace('"body":{', '"body":{"extra":1,'),
    full.replace('"pts":[[1,2,0.5]]', '"pts":[[1,2,"x"]]'), full.replace('"title"', '"lost"'),
    full.replace('"made":1,', '"made":-1,'), full.replace('"id":"board:ink-canary"', '"id":"board:ink-others"'),
    full.replace('"study_reviews"', '"study_assistants"'), full.replace('"user"', '"session"'), full.replace('"user"', '"bearer_token"'),
    full.replace('"remarks":[]', '"remarks":{}'), full.replace('"disputed":false', '"disputed":0'),
    ...Object.keys(tables).map((key) => {
      const bad = structuredClone(tables);
      const group = bad[key as keyof typeof tables] as unknown[];
      group.push(group[0]);
      return lines(bad).join("");
    }),
  ];
  let calls = 0;
  const guard = { db, evidence: async () => { calls++; return evidence; } };
  const before = await state();
  for (const input of [Buffer.of(1, 2), copy.subarray(0, -1), Buffer.concat([copy, Buffer.of(0, 42)]), gzipSync(Buffer.of(0xff)),
    Buffer.alloc(16_000_001), gzipSync("\n".repeat(100_004)), ...damaged.map((s) => gzipSync(s))])
    await assert.rejects(prepareRecovery(input, guard), /Invalid nightly copy/);
  assert.equal(calls, 0);
  assert.deepEqual(await state(), before);
});

test("CLI has no connection settings or trust override, defaults to dry-run and never prints input or diagnostics", () => {
  const dir = mkdtempSync(join(tmpdir(), "recovery-"));
  const file = join(dir, "private-canary.jsonl.gz");
  const run = (...args: string[]) => spawnSync(process.execPath, ["scripts/bring-back.mjs", file, ...args], { encoding: "utf8", env: { NODE_ENV: "test" } });
  try {
    writeFileSync(file, copy);
    const preview = run();
    const refused = run("--write");
    assert.equal(preview.status, 0);
    assert.equal(refused.status, 1);
    assert.equal(preview.stdout, refused.stdout);
    assert.deepEqual(JSON.parse(preview.stdout).quarantined, { papers: 2, reviews: 1 });
    const extra = run("--write", "--evidence", file);
    writeFileSync(file, gzipSync('{"reader":"reader-canary","answer":"answer-canary"'));
    const invalid = run("--write");
    rmSync(file);
    const absent = run();
    for (const attempt of [extra, invalid, absent]) assert.equal(attempt.status, 1);
    for (const attempt of [preview, refused, extra, invalid, absent])
      assert.doesNotMatch(attempt.stdout + attempt.stderr, /canary|@|22222222|stack|Error:|ENOENT| at /);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
