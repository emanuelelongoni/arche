import { execFile } from "node:child_process";
import { writeFile } from "node:fs/promises";
import { request as httpRequest } from "node:http";
import { promisify } from "node:util";
import { gunzipSync, gzipSync } from "node:zlib";
import { expect, test, type Page } from "@playwright/test";
import { VERSION } from "../../lib/study/backup";
import { board, device, drawn, settled, signIn, write } from "./account";

const NEON = "http://localhost:3178";
const secret = { authorization: "Bearer a secret for the tests" };
const run = promisify(execFile);
const sql = async (query: string, params: string[] = [], db = "arche") => {
  const r = await fetch(`${NEON}/sql`, { method: "POST", body: JSON.stringify({ query, params }), headers: { "neon-connection-string": `x/${db}` } });
  return ((await r.json()) as { rows: string[][] }).rows;
};
const stored = async () => ((await (await fetch(`${NEON}/blob/?prefix=nightly/`)).json()) as { blobs: { pathname: string; raw: string }[] }).blobs;

test("the nightly copy is made for nobody but the schedule, holds everything, and can be brought back", async ({ browser, request }, info) => {
  expect((await request.get("/api/nightly")).status()).toBe(401);
  expect((await request.get("/api/nightly", { headers: { authorization: "Bearer another secret, wrong" } })).status()).toBe(401);
  const pad = await device(browser);
  await signIn(pad, "nightly");
  await board(pad);
  await write(pad, 400);
  await expect(drawn(pad)).toHaveCount(1);
  await settled(pad);

  await sql("insert into study_editorial (id, reader, page, title, words) values (gen_random_uuid(), 'user-nightly', '/about', 'T', 'Of the night')");
  for (const [pathname, days] of [["nightly/old", 31], ["nightly/recent", 29]]) await fetch(`${NEON}/blob/older`, { method: "POST", body: JSON.stringify({ pathname, days }) });
  const made = await request.get("/api/nightly", { headers: secret });
  expect(made.status()).toBe(200);
  const { name, thrownAway } = (await made.json()) as { name: string; thrownAway: number };
  expect(thrownAway).toBe(1);
  const files = await stored();
  expect(files.map((f) => f.pathname).sort()).toEqual([name, "nightly/recent"].sort());
  const file = Buffer.from(files.find((f) => f.pathname === name)!.raw, "base64");
  const lines = gunzipSync(file).toString().trim().split("\n");
  expect(lines.filter((l) => l.includes("nightly@example.org"))).toHaveLength(1);

  // Into an empty database, where one reader has signed up again meanwhile.
  await sql(`insert into neon_auth."user" values ('user-new', 'nightly@example.org', '', true, now())`, [], "spare");
  await sql("create table study_readers (reader text primary key, version bigint not null, life bigint not null default 0)", [], "spare");
  await sql("create table study_papers (reader text not null references study_readers on delete cascade, id text not null, version bigint not null, body json, size int not null, stored timestamptz not null default now(), primary key (reader, id))", [], "spare");
  await sql("create table study_reviews (id uuid primary key default gen_random_uuid(), reader text not null, asked timestamptz not null default now(), exercise text, source text, remarks json, outcome text, disputed boolean not null default false, used json)", [], "spare");
  await sql("create table study_editors (email text primary key, since timestamptz not null default now())", [], "spare");
  await sql("create table study_editorial (id uuid primary key, reader text not null, page text not null, title text not null, spot json, words text not null, version text, made timestamptz not null default now(), changed timestamptz not null default now(), handed timestamptz, reply text, replied timestamptz, settled timestamptz)", [], "spare");
  const path = info.outputPath("copy.jsonl.gz");
  const back = (...more: string[]) => run("node", ["scripts/bring-back.mjs", path, ...more], { env: { ...process.env, DATABASE_URL: "postgresql://reader:none@db.test.invalid/spare", ARCHE_TEST_SQL: `${NEON}/sql` } });
  const all = "select id, version, body::text, size, stored from study_papers where reader = $1 order by id";

  // One that broke off is refused, and without --write nothing happens.
  await writeFile(path, (await import("node:zlib")).gzipSync(lines.slice(0, -1).join("\n")));
  await expect(back("--write")).rejects.toThrow(/broke off/);
  await writeFile(path, file);
  await back();
  expect(await sql("select count(*) from study_papers", [], "spare")).toEqual([["0"]]);
  await back("--write");
  const [was, is] = [await sql(all, ["user-nightly"]), await sql(all, ["user-new"], "spare")];
  expect(was.length).toBeGreaterThan(0);
  const plain = (rows: string[][]) => rows.map(([id, version, body, size, at]) => [id, version, JSON.parse(body), size, Date.parse(at)]);
  expect(plain(is)).toEqual(plain(was));
  expect(await sql("select reader from study_editorial where words = 'Of the night'", [], "spare")).toEqual([["user-new"]]);
  // Again changes nothing.
  await back("--write");
  expect(plain(await sql(all, ["user-new"], "spare"))).toEqual(plain(was));
});

const boards = (page: Page) => page.locator(".boards__face");
test("after a copy was brought back, a browser puts together what it holds and what the account holds", async ({ browser }) => {
  const pad = await device(browser);
  await signIn(pad, "back");
  await board(pad);
  await settled(pad);
  const [[id, version, body, size]] = await sql("select id, version, body::text, size from study_papers where reader = 'user-back' and id like 'board:%'");
  await board(pad);
  await settled(pad);
  await expect(boards(pad)).toHaveCount(2);
  // The account goes back to its first whiteboard, and holds one more that this browser never saw.
  await sql("delete from study_papers where reader = 'user-back'");
  await sql("insert into study_papers values ('user-back', $1, $2, $3::json, $4)", [id, version, body, size]);
  await sql("insert into study_papers values ('user-back', 'board:elsewhere', $1::bigint + 1, $2::json, $3)", [version, body.replace(id, "board:elsewhere"), size]);
  await sql("update study_readers set version = $1::bigint + 1, life = 7 where reader = 'user-back'", [version]);
  await settled(pad);
  await expect(boards(pad)).toHaveCount(3);
  await expect.poll(() => sql("select count(*) from study_papers where reader = 'user-back' and id like 'board:%'")).toEqual([["3"]]);
});

for (const who of ["leaving", "stale"])
  test(`an account can be deleted with all that is in it (${who})`, async ({ browser }) => {
    const pad = await device(browser);
    await signIn(pad, who);
    await board(pad);
    await settled(pad);
    await pad.goto("/account");
    await pad.getByRole("button", { name: "Delete my account" }).click();
    await pad.getByRole("button", { name: "Delete my account for good" }).click();
    await expect(pad.getByLabel("Your email address")).toBeVisible();
    for (const table of ["study_readers", "study_papers", "study_reviews", "study_handwriting", "study_assistants"]) expect(await sql(`select count(*) from ${table} where reader = $1`, [`user-${who}`])).toEqual([["0"]]);
    expect(await sql(`select count(*) from neon_auth."user" where id = $1`, [`user-${who}`])).toEqual([["0"]]);
    expect(await pad.evaluate(async () => (await indexedDB.databases()).map((d) => d.name).filter((n) => n !== "arche-study"))).toEqual([]);
  });

const TABLES = ["study_readers", "study_papers", "study_reviews", "study_handwriting", "study_assistants"];
const rowsOf = async (who: string) => Promise.all(TABLES.map(async (t) => Number((await sql(`select count(*) from ${t} where reader = $1`, [who]))[0][0])));
for (const when of ["while it is on its way", "from a device that has not heard of it"])
  test(`nothing is added to an account that is deleted: ${when}`, async ({ browser, baseURL }) => {
    const name = when.startsWith("while") ? "midway" : "elsewhere";
    const pad = await device(browser);
    await signIn(pad, name);
    await board(pad);
    await settled(pad);
    const [id, body] = (await sql("select id, body::text from study_papers where reader = $1 and body is not null limit 1", [`user-${name}`]))[0];
    const question = gzipSync(JSON.stringify({ reader: `user-${name}`, form: VERSION, since: 0, life: 0, send: [{ id, version: 0, paper: JSON.parse(body) }] }));
    const cookie = (await pad.context().cookies()).map((c) => `${c.name}=${c.value}`).join("; ");
    // The head of the request is enough for the sign-in check. The rest follows when the account is gone.
    let status = 0;
    const post = httpRequest(`${baseURL}/api/papers`, { method: "POST", headers: { cookie, "content-type": "application/octet-stream", "transfer-encoding": "chunked" } });
    const answered = new Promise<void>((done, failed) => post.on("error", failed).on("response", (r) => ((status = r.statusCode!), r.resume().on("end", done))));
    if (name === "midway") {
      post.write(question.subarray(0, 10));
      await pad.waitForTimeout(700);
    }
    const gone = await pad.evaluate((who) => fetch(`/api/account?reader=${who}`, { method: "DELETE" }).then((r) => r.status), `user-${name}`);
    expect(gone).toBe(200);
    post.end(name === "midway" ? question.subarray(10) : question);
    await answered;
    expect(status).toBe(401);
    expect(await rowsOf(`user-${name}`)).toEqual(TABLES.map(() => 0));
  });
