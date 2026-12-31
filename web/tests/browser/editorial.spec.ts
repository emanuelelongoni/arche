import { expect, test, type Page } from "@playwright/test";
import { device, signIn } from "./account";

const READING = "/read/dev.grp.cosets.lagrange.equal-cosets";
const NEON = "http://localhost:3178";
const sql = async (query: string, params: string[] = []) =>
  ((await (await fetch(`${NEON}/sql`, { method: "POST", body: JSON.stringify({ query, params }), headers: { "neon-connection-string": "x/arche" } })).json()) as { rows: string[][] }).rows;
const api = (page: Page, method: string, body?: object, path = "/api/editorial") =>
  page.evaluate(([m, b, p]) => fetch(p, { method: m, ...(b && { body: b }) }).then((r) => r.status), [method, body && JSON.stringify(body), path] as const);
const some = (more: object = {}) => ({ id: crypto.randomUUID(), page: "/about", title: "T", words: "Words of a test", spot: null, ...more });
const comment = (page: Page) => page.getByRole("button", { name: "Comment as editor" });
const field = (page: Page) => page.getByLabel("Your comment");

// The tests here share the one editor whom the settings name.
test.describe.configure({ mode: "serial" });

test("an editor comments on marked words, on a part and on a whole page, and settles it", async ({ browser }) => {
  const page = await device(browser);
  await signIn(page, "chief");
  await page.goto(READING);
  await expect(comment(page)).toBeVisible();
  const first = page.locator("main p").first();
  await first.selectText();
  await page.getByRole("button", { name: "Comment", exact: true }).click();
  await field(page).fill('False for $n = 1$ <img src=x onerror="window.broken=1">');
  // What was not kept yet is there again after a reload.
  await page.reload();
  await expect(field(page)).toHaveValue(/^False for/);
  await page.getByRole("button", { name: "Keep", exact: true }).click();
  const list = page.getByRole("region", { name: "Editors' comments on this page" });
  await expect(list).toContainText("False for");
  await expect(list.locator(".katex")).not.toHaveCount(0);
  expect(await page.evaluate(() => "broken" in window)).toBe(false);

  // The pin stands beside the words, also after scrolling and after the page has grown above it.
  const pin = page.getByRole("button", { name: "Editors' comment 1" });
  const apart = async () => Math.abs((await pin.boundingBox())!.y - (await first.boundingBox())!.y);
  await expect.poll(apart).toBeLessThan(40);
  await page.evaluate(() => (document.querySelector<HTMLElement>("main")!.style.paddingTop = "300px"));
  await expect.poll(apart).toBeLessThan(40);
  await page.evaluate(() => scrollTo(0, 200));
  await expect.poll(apart).toBeLessThan(40);

  await list.getByRole("button", { name: "Close" }).click();
  await comment(page).click();
  await page.locator("main h2").first().click({ force: true });
  await field(page).fill("This heading says nothing.");
  await field(page).press("Control+Enter");
  await expect(list.locator("article")).toHaveCount(2);

  await page.goto("/map");
  await comment(page).click();
  await page.keyboard.press("Escape");
  await expect(page.getByText("Press what you mean")).toHaveCount(0);

  await page.goto("/editorial");
  // Another file's test may have put a comment on another page.
  const here = page.locator("main section", { has: page.locator(`h2 a[href="${READING}"]`) }).locator("article");
  await expect(here).toHaveCount(2);
  await page.context().grantPermissions(["clipboard-read", "clipboard-write"]);
  await page.getByRole("button", { name: /^Copy \d+ new for Claude/ }).click();
  await expect(page.getByText(/^Copied: \d+ comments/)).toBeVisible();
  const copied = await page.evaluate(() => navigator.clipboard.readText());
  expect(copied).toContain(`(\`${READING}\`)`);
  expect(copied).not.toContain("@");
  await here.first().getByRole("button", { name: "Settled" }).click();
  await expect(here).toHaveCount(1);
});

test("what an editor has written is not lost by looking at something else", async ({ browser }) => {
  const page = await device(browser);
  await signIn(page, "chief");
  await page.goto(READING);
  const list = page.getByRole("region", { name: "Editors' comments on this page" });
  const heading = () => page.locator("main h2").first().click({ force: true });
  await comment(page).click();
  await heading();
  await field(page).fill("A long unfinished comment");
  await page.getByRole("button", { name: /^Comments, / }).click();
  await expect(list).toContainText("A long unfinished comment");
  // Another one beside it, left with Escape.
  await comment(page).click();
  await heading();
  await field(page).fill("B");
  await field(page).press("Escape");
  await expect(list.getByText("Not kept yet")).toHaveCount(2);
  await list.locator("article", { hasText: "A long unfinished" }).getByRole("button", { name: "Go on writing" }).click();
  await expect(field(page)).toHaveValue("A long unfinished comment");
  await page.getByRole("button", { name: "Discard" }).click();
  await comment(page).click();
  await page.keyboard.press("Escape");
  await page.reload();
  await expect(field(page)).toHaveValue("B");

  // The sign-in runs out while somebody writes.
  const cookies = await page.context().cookies();
  await page.context().clearCookies();
  await page.getByRole("button", { name: "Keep", exact: true }).click();
  await expect(page.getByText("You are signed out")).toBeVisible();
  await expect(field(page)).toHaveValue("B");
  await page.context().addCookies(cookies);
  await page.getByRole("button", { name: "Keep", exact: true }).click();
  await expect(list).toContainText("B");
  await expect(field(page)).toHaveCount(0);
  await sql("delete from study_editorial where words = 'B'");
});

test("nobody but editors reads, writes or changes a comment", async ({ browser, request }) => {
  expect((await request.get("/api/editorial")).status()).toBe(401);
  expect((await request.post("/api/editorial", { data: some() })).status()).toBe(401);
  const page = await device(browser);
  await signIn(page, "reader-only");
  // The browser believes it is an editor, and the server does not.
  await page.evaluate(() => localStorage.setItem("arche-editor.user-reader-only", JSON.stringify({ yes: true, at: Date.now() })));
  const [[theirs, changed]] = await sql("select id, changed::text from study_editorial limit 1");
  expect(await api(page, "GET")).toBe(403);
  expect(await api(page, "POST", some())).toBe(403);
  expect(await api(page, "PATCH", { comments: [{ id: theirs, changed }], settled: true })).toBe(403);
  expect(await api(page, "DELETE", undefined, `/api/editorial?id=${theirs}`)).toBe(403);
  expect(await api(page, "GET", undefined, "/api/editorial/editors")).toBe(403);
  expect(await api(page, "POST", { email: "reader-only@example.org" }, "/api/editorial/editors")).toBe(403);
  await page.goto(READING);
  await page.waitForTimeout(1500);
  await expect(comment(page)).toHaveCount(0);
  await page.goto("/editorial");
  await expect(page.getByText("Only editors can read this")).toBeVisible();
});

test("a tagged editor comments at once, changes only their own, and stops when the tag goes", async ({ browser }) => {
  const chief = await device(browser);
  await signIn(chief, "chief");
  await chief.goto("/editorial");
  await chief.getByLabel(/Tag another editor/).fill("Second@example.org");
  await chief.getByRole("button", { name: "Tag", exact: true }).click();
  await expect(chief.getByText("second@example.org")).toBeVisible();

  const page = await device(browser);
  await signIn(page, "second");
  const mine = some();
  expect(await api(page, "POST", mine)).toBe(200);
  // The same once more is one comment.
  expect(await api(page, "POST", mine)).toBe(200);
  expect(await sql("select count(*) from study_editorial where reader = 'user-second'")).toEqual([["1"]]);
  expect(await api(page, "POST", { ...mine, page: "//elsewhere.example" })).toBe(400);
  const [[theirs]] = await sql("select id from study_editorial where reader = 'user-chief' limit 1");
  expect(await api(page, "POST", some({ id: theirs }))).toBe(403);
  expect(await api(page, "DELETE", undefined, `/api/editorial?id=${theirs}`)).toBe(404);
  // They may comment, and not tag others.
  expect(await api(page, "GET", undefined, "/api/editorial/editors")).toBe(403);
  // Settled, and then said in other words: it is open again.
  const now = async () => ({ id: mine.id, changed: (await sql("select changed::text from study_editorial where id = $1", [mine.id]))[0][0] });
  const before = await now();
  expect(await api(page, "PATCH", { comments: [before], settled: true })).toBe(200);
  expect(await api(page, "POST", { ...mine, words: "Other words" })).toBe(200);
  // Nobody settles or hands on new words by looking at the old ones.
  expect(await api(chief, "PATCH", { comments: [before], settled: true })).toBe(409);
  expect(await api(chief, "PATCH", { comments: [before], handed: true })).toBe(409);
  expect(await sql("select settled, words from study_editorial where id = $1", [mine.id])).toEqual([[null, "Other words"]]);
  // On a day with too many, a kept comment can still be changed, and a new one is refused aloud.
  await sql("insert into study_editorial (id, reader, page, title, words) select gen_random_uuid(), 'user-second', '/about', 'T', 'Many' from generate_series(1, 500)");
  expect(await api(page, "POST", some())).toBe(429);
  expect(await api(page, "POST", { ...mine, words: "Changed all the same" })).toBe(200);
  expect(await sql("select words from study_editorial where id = $1", [mine.id])).toEqual([["Changed all the same"]]);
  await sql("delete from study_editorial where words = 'Many'");
  // An address that its owner has not confirmed does not count.
  await sql(`update neon_auth."user" set "emailVerified" = false where id = 'user-second'`);
  expect(await api(page, "GET")).toBe(403);
  await sql(`update neon_auth."user" set "emailVerified" = true where id = 'user-second'`);
  expect(await api(page, "GET")).toBe(200);

  await chief.getByRole("button", { name: "No longer an editor" }).click();
  await expect(chief.getByText("second@example.org")).toHaveCount(0);
  expect(await api(page, "GET")).toBe(403);
});

test("an editor can comment on an entry that lies open beside the text", async ({ browser }) => {
  const page = await device(browser);
  await signIn(page, "chief");
  await page.goto(READING);
  await expect(comment(page)).toBeVisible();
  await page.locator('main p a[href^="/atom/"]:not([data-leave])').first().click();
  const sheet = page.locator(".sheet");
  await expect(sheet.locator(".sheet__body p").first()).toBeVisible();
  await comment(page).click();
  await sheet.locator(".sheet__body p").first().click({ force: true });
  await field(page).fill("About the entry");
  await page.getByRole("button", { name: "Keep", exact: true }).click();
  await expect.poll(() => sql("select spot->>'within' from study_editorial where words = 'About the entry'")).toEqual([[expect.stringMatching(/^[a-z]+\./)]]);
});

test("Claude reads the open comments with its key, asks, is answered and settles", async ({ browser, request }) => {
  const work = "/api/editorial/work";
  const key = { authorization: "Bearer a key of thirty-two letters, for the tests" };
  type Open = { id: string; changed: string; words: string; reply: string | null; handed: string | null };
  const open = async () => ((await (await request.get(work, { headers: key })).json()) as { comments: Open[] }).comments;
  const say = async (data: object[]) => ((await (await request.post(work, { headers: key, data })).json()) as { done: string[] }).done;

  const page = await device(browser);
  await signIn(page, "chief");
  const mine = some({ page: READING, words: "The bound is wrong" });
  expect(await api(page, "POST", mine)).toBe(200);
  // Not without the key, and an editor's sign-in is no key.
  expect((await request.get(work)).status()).toBe(403);
  expect((await request.get(work, { headers: { authorization: "Bearer wrong" } })).status()).toBe(403);
  expect((await request.post(work, { data: [] })).status()).toBe(403);
  expect(await api(page, "GET", undefined, work)).toBe(403);
  // The key opens this and nothing else.
  expect((await request.get("/api/editorial", { headers: key })).status()).toBe(401);
  expect((await request.get("/api/editorial/editors", { headers: key })).status()).toBe(403);

  const read = (await open()).find((c) => c.id === mine.id)!;
  expect(JSON.stringify(await open())).not.toMatch(/@|user-chief/);
  expect(await say([{ id: mine.id, changed: read.changed, reply: "Which bound do you mean?" }])).toEqual([mine.id]);

  await page.goto(READING);
  await page.getByRole("button", { name: /^Comments, / }).click();
  const list = page.getByRole("region", { name: "Editors' comments on this page" });
  await expect(list.getByText("Claude waits for your answer")).toBeVisible();
  await list.getByRole("button", { name: "Answer" }).click();
  await expect(page.getByText("Which bound do you mean?")).toBeVisible();
  await field(page).fill("The bound is wrong: the second one");
  await page.getByRole("button", { name: "Keep", exact: true }).click();
  await expect.poll(async () => (await open()).find((c) => c.id === mine.id)).toMatchObject({ words: "The bound is wrong: the second one", reply: "Which bound do you mean?", handed: null });

  // Taken once more, it is Claude's turn and not the editor's, whatever was said before.
  const answered = (await open()).find((c) => c.id === mine.id)!;
  expect(await say([{ id: mine.id, changed: answered.changed }])).toEqual([mine.id]);
  expect((await open()).find((c) => c.id === mine.id)).toMatchObject({ handed: expect.any(String), replied: null, reply: "Which bound do you mean?" });

  // What was read before the answer came settles nothing.
  expect(await say([{ id: mine.id, changed: read.changed, reply: "Done.", settles: true }])).toEqual([]);
  const now = (await open()).find((c) => c.id === mine.id)!;
  expect(await say([{ id: mine.id, changed: now.changed, reply: "Done.", settles: true }])).toEqual([mine.id]);
  expect((await open()).some((c) => c.id === mine.id)).toBe(false);
  // Opened again by hand, it is new for Claude, with the answer it had.
  expect(await api(page, "PATCH", { comments: [{ id: mine.id, changed: now.changed }], settled: false })).toBe(200);
  expect((await open()).find((c) => c.id === mine.id)).toMatchObject({ reply: "Done.", handed: null });
  // Whoever says the same once more after an answer insists.
  expect(await say([{ id: mine.id, changed: now.changed, reply: "It is right, because" }])).toEqual([mine.id]);
  expect(await api(page, "POST", { ...mine, words: now.words })).toBe(200);
  expect((await open()).find((c) => c.id === mine.id)).toMatchObject({ handed: null, words: now.words });
});

test("a visitor without an account asks nothing about editors", async ({ page }) => {
  const asked: string[] = [];
  page.on("request", (r) => void (r.url().includes("editorial") && asked.push(r.url())));
  await page.goto(READING);
  await page.waitForTimeout(3000);
  expect(asked).toEqual([]);
  await expect(comment(page)).toHaveCount(0);
});
