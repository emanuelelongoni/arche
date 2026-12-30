import { expect, test, type Page } from "@playwright/test";
import { inkReady } from "./reading";
import { board, drawn, write } from "./account";

test.use({ serviceWorkers: "allow" });
const READING = "/read/dev.grp.cosets.lagrange.equal-cosets";
const kept = (page: Page) => page.evaluate(async () => (await (await caches.open("arche-pages-1")).keys()).map((k) => new URL(k.url).pathname));
const ready = async (page: Page) => {
  await page.goto("/desk");
  await page.evaluate(() => navigator.serviceWorker.ready);
  await expect.poll(() => kept(page)).toEqual(expect.arrayContaining(["/offline", "/desk", "/account", "/board/kept-for-all"]));
};

test("what was opened opens again without a connection, with its fonts and scripts", async ({ page, context }) => {
  test.slow();
  const faults: string[] = [];
  page.on("pageerror", (e) => faults.push(e.message));
  await ready(page);
  // One by its address and one by a link, which brings only a part of the page.
  await page.goto(READING);
  await expect.poll(() => kept(page)).toContain(READING);
  await page.goto("/inquiry/fibres");
  const link = page.locator(".rows a[href^='/read/']").first();
  const second = (await link.getAttribute("href"))!;
  await link.click();
  await page.waitForURL(`**${second}`);
  await expect.poll(() => kept(page), { timeout: 15_000 }).toContain(second);
  await page.waitForTimeout(1500);

  await context.setOffline(true);
  await page.goto(READING);
  await expect(page.locator("main h1")).toBeVisible();
  expect(await page.evaluate(async () => (await document.fonts.ready, [...document.fonts].some((f) => f.status === "loaded" && /newsreader/i.test(f.family))))).toBe(true);
  // What is written on it is kept as always.
  await write(page, 400);
  await expect(drawn(page)).toHaveCount(1);
  await page.reload();
  await inkReady(page);
  await expect(drawn(page)).toHaveCount(1);
  // A link leads on to a kept page, and to the list where one is not kept.
  await page.goto("/offline");
  await page.locator(`.rows a[href="${second}"]`).click();
  await page.waitForURL(`**${second}`);
  await expect(page.locator("main h1")).toBeVisible();
  await page.goto("/atom/nt.primes.infinite");
  await expect(page.getByRole("heading", { name: "Without a connection" })).toBeVisible();
  expect(faults).toEqual([]);
});

test("a whiteboard can be begun and opened again without a connection", async ({ page, context }) => {
  await ready(page);
  await page.goto("/desk");
  await board(page);
  await page.waitForTimeout(1500);
  await context.setOffline(true);
  await board(page);
  await write(page, 400);
  await expect(drawn(page)).toHaveCount(1);
  const mine = page.url();
  await page.goto("/desk");
  await expect(page.locator(".boards__face")).toHaveCount(2);
  await page.goto(mine);
  await expect(drawn(page)).toHaveCount(1);
});

test("an inquiry's readings can all be kept at once", async ({ page, context }) => {
  await ready(page);
  await page.goto("/inquiry/fibres");
  await page.getByRole("button", { name: "Keep these readings on this device" }).click();
  await expect(page.getByText("They are on this device now")).toBeVisible({ timeout: 25_000 });
  const all = await page.locator(".links .rows a[href^='/read/dev.']").evaluateAll((as) => as.map((a) => a.getAttribute("href")!));
  await context.setOffline(true);
  await page.goto(all.at(-1)!);
  await expect(page.locator("main h1")).toBeVisible();
});

test("nothing of an account is kept", async ({ page }) => {
  await ready(page);
  await page.evaluate(() => fetch("/api/account").then((r) => r.text()));
  const names = await page.evaluate(async () => (await Promise.all((await caches.keys()).map(async (n) => (await (await caches.open(n)).keys()).map((k) => k.url)))).flat());
  expect(names.filter((n) => n.includes("/api/"))).toEqual([]);
});
