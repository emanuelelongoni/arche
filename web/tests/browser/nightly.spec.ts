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

test("the schedule makes a private copy and a new owner of the address inherits nothing", async ({ browser, request }, info) => {
  expect((await request.get("/api/nightly")).status()).toBe(401);
  expect((await request.get("/api/nightly", { headers: { authorization: "Bearer another secret, wrong" } })).status()).toBe(401);
  const pad = await device(browser);
  await signIn(pad, "nightly");
  await board(pad);
  await write(pad, 400);
  await expect(drawn(pad)).toHaveCount(1);
  await settled(pad);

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

  // The address is now in use by a different account. Neither the old identity nor its work should appear.
  await sql(`insert into neon_auth."user" values ('user-new', 'nightly@example.org', '', true, now())`, [], "spare");
  await sql("create table study_readers (reader text primary key, version bigint not null, life bigint not null default 0)", [], "spare");
  await sql("create table study_papers (reader text not null references study_readers on delete cascade, id text not null, version bigint not null, body json, size int not null, stored timestamptz not null default now(), primary key (reader, id))", [], "spare");
  await sql("create table study_reviews (id uuid primary key default gen_random_uuid(), reader text not null, asked timestamptz not null default now(), exercise text, source text, remarks json, outcome text, disputed boolean not null default false, used json)", [], "spare");
  const path = info.outputPath("copy.jsonl.gz");
  // No inherited settings. Both the endpoint and the disposable database belong to the test server.
  const env: NodeJS.ProcessEnv = { NODE_ENV: "test", DATABASE_URL: "postgresql://reader:none@db.test.invalid/spare", ARCHE_TEST_SQL: `${NEON}/sql` };
  const back = (...args: string[]) => run(process.execPath, ["scripts/bring-back.mjs", path, ...args], { env });
  const count = (table: string) => sql(`select count(*) from ${table}`, [], "spare");
  await writeFile(path, gzipSync(lines.slice(0, -1).join("\n")));
  await expect(back("--write")).rejects.toThrow();
  await writeFile(path, file);
  const preview = await back();
  expect(await count("study_papers")).toEqual([["0"]]);
  const refused = await back("--write").then(() => false, () => true);
  expect(await count("study_papers")).toEqual([["0"]]);
  expect(await count("study_readers")).toEqual([["0"]]);
  expect(await count("study_reviews")).toEqual([["0"]]);
  expect(await count('neon_auth."user"')).toEqual([["1"]]);
  expect(refused).toBe(true);
  expect(preview.stdout).toContain("quarantined");
  expect(preview.stdout).not.toMatch(/nightly@example|user-nightly|user-new|board:/);
});

const boards = (page: Page) => page.locator(".boards__face");
test("a fresh paper version reaches a stale browser without re-offering an erased board", async ({ browser }) => {
  const pad = await device(browser);
  await signIn(pad, "returning");
  await board(pad);
  await settled(pad);
  await expect(boards(pad)).toHaveCount(1);
  await pad.context().setOffline(true);

  // Simulate the resulting server state. Another device erased this board, and an unrelated
  // recovered board is now above the cursor. The reader's life has not changed.
  const [[id, body]] = await sql("select id, body::text from study_papers where reader = 'user-returning' and id like 'board:%'");
  const [[head]] = await sql("update study_readers set version = version + 2 where reader = 'user-returning' returning version");
  await sql("update study_papers set body = null, size = 0, version = $1::bigint - 1 where reader = 'user-returning' and id = $2", [head, id]);
  const recovered = body.replace(id, "board:recovered");
  await sql("insert into study_papers values ('user-returning', 'board:recovered', $1, $2::json, $3)", [head, recovered, String(recovered.length)]);

  await pad.context().setOffline(false);
  await settled(pad);
  await expect(boards(pad)).toHaveCount(1);
  await expect(boards(pad)).toHaveAttribute("href", "/board/recovered");
  expect(await sql("select body is null from study_papers where reader = 'user-returning' and id = $1", [id])).toEqual([["t"]]);
  expect(await sql("select version, life from study_readers where reader = 'user-returning'")).toEqual([[head, "0"]]);
});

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
