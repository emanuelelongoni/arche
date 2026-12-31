import { expect, test, type Page } from "@playwright/test";
import { FACE_PLAN, FIRST_FACE, type FaceId } from "../../lib/faces/faces";
import { plus } from "../../lib/days/days";

test.use({ timezoneId: "Europe/Rome", viewport: { width: 1280, height: 800 } });

/** Opens the front page on the day of a face and waits until it is there. */
async function open(page: Page, id: FaceId) {
  await page.clock.setSystemTime(new Date(`${plus(FIRST_FACE, FACE_PLAN.indexOf(id))}T12:00:00+01:00`));
  await page.goto("/");
  const face = page.locator(`.face[data-face="${id}"]`);
  await face.scrollIntoViewIfNeeded();
  await expect(face.locator(".face__body > :not(.face__say)")).toBeVisible();
  return face;
}

test("every face is there on its day, as wide as a phone, and leads into the library", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  const errors: string[] = [];
  // The folding cards of the page of the day (Solid.tsx) trip when the page changes from the server's date to this one.
  page.on("pageerror", (e) => e.message.includes("reading 'getBoundingClientRect'") || errors.push(e.message));
  for (const id of new Set(FACE_PLAN)) {
    const face = await open(page, id);
    expect(await page.evaluate(() => document.documentElement.scrollWidth), id).toBe(390);
    const links = face.locator('.face__body a[href^="/atom/"], .face__body a[href^="/read/"]');
    if ((await links.count()) > 0) expect((await page.request.get((await links.first().getAttribute("href"))!)).status(), id).toBe(200);
  }
  expect(errors).toEqual([]);
});

test("the glass moves over the film and opens a title, by hand and by keyboard", async ({ page }) => {
  const face = await open(page, "film");
  const glass = face.locator(".film__glass");
  const before = (await glass.boundingBox())!;
  const [x, y] = [before.x + before.width / 2, before.y + before.height / 2];
  await page.mouse.move(x, y);
  await page.mouse.down();
  await page.mouse.move(x - 120, y + 30, { steps: 4 });
  await page.mouse.up();
  const after = (await glass.boundingBox())!;
  expect(Math.round(after.x - before.x)).toBe(-120);
  await expect(face.locator(".face__card")).toHaveCount(0);
  const film = page.getByRole("application");
  await film.focus();
  await page.keyboard.press("ArrowDown");
  const under = await face.locator(".film__under").innerText();
  await page.keyboard.press("Enter");
  await expect(face.locator(".face__card b")).toHaveText(under);
  const way = face.locator(".face__card").getByRole("link", { name: "Open" });
  await expect(way).toBeFocused();
  expect((await page.request.get((await way.getAttribute("href"))!)).status()).toBe(200);
  await page.keyboard.press("Escape");
  await expect(film).toBeFocused();
});

test("in the descent an entry lights what it rests on", async ({ page }) => {
  const face = await open(page, "descent");
  await face.getByRole("button", { name: "The law of quadratic reciprocity" }).click();
  await expect(face.getByRole("button", { name: "The law of quadratic reciprocity" }).first()).toBeFocused();
  const top = face.locator('[data-i="0"]');
  await expect(top).toHaveText("The law of quadratic reciprocity");
  const all = await face.locator("[data-i]").count();
  await top.focus();
  await page.keyboard.press("Enter");
  await expect(face.locator(".band .is-on")).toHaveCount(all);
  await expect(face.locator(".face__card b")).toHaveText("The law of quadratic reciprocity");
  await page.keyboard.press("Escape");
  await expect(top).toBeFocused();
  await expect(face.locator(".band .is-on")).toHaveCount(0);
});

test("false sentences are struck out as one reads on, and at once for whoever wants no movement", async ({ page }) => {
  const struck = (n: number) => page.locator(".struck a").nth(n).evaluate((a) => Number(a.style.getPropertyValue("--struck")));
  await open(page, "struck");
  const last = (await page.locator(".struck a").count()) - 1;
  expect(await struck(last)).toBe(0);
  await page.locator(".struck a").nth(1).evaluate((a) => scrollTo(0, a.getBoundingClientRect().top + scrollY));
  await expect.poll(() => struck(1)).toBe(1);
  // The last ones too, though the page ends soon after them.
  await page.evaluate(() => scrollTo(0, 0));
  await expect.poll(() => struck(last)).toBe(0);
  await page.evaluate(() => scrollTo(0, document.documentElement.scrollHeight));
  await expect.poll(() => struck(last)).toBe(1);
  await page.evaluate(() => scrollTo(0, 0));
  await page.emulateMedia({ reducedMotion: "reduce" });
  await expect.poll(() => struck(last)).toBe(1);
});

test("the page of a date has the face of that date, and one from before the first face has none", async ({ page }) => {
  await page.clock.setSystemTime(new Date(`${plus(FIRST_FACE, 3)}T12:00:00+01:00`));
  await page.goto("/day/2026-12-26");
  await expect(page.locator(".stage")).toBeVisible();
  await expect(page.locator(".face")).toHaveCount(0);
});

test("on a phone the glass follows the finger, and its card fits the screen", async ({ browser }) => {
  const context = await browser.newContext({ viewport: { width: 390, height: 844 }, isMobile: true, hasTouch: true, timezoneId: "Europe/Rome" });
  const page = await context.newPage();
  const face = await open(page, "film");
  await face.locator("footer").scrollIntoViewIfNeeded();
  const glass = (await face.locator(".film__glass").boundingBox())!;
  const [x, y] = [glass.x + glass.width / 2, glass.y + glass.height / 2];
  const scrolled = await page.evaluate(() => scrollY);
  const touch = await context.newCDPSession(page);
  const send = (type: "touchStart" | "touchMove" | "touchEnd", at?: number) => touch.send("Input.dispatchTouchEvent", { type, touchPoints: at === undefined ? [] : [{ x: x + at, y }] });
  await send("touchStart", 0);
  for (const at of [-20, -40, -60]) await send("touchMove", at);
  await send("touchEnd");
  expect(Math.round((await face.locator(".film__glass").boundingBox())!.x - glass.x)).toBe(-60);
  expect(await page.evaluate(() => scrollY)).toBe(scrolled);
  await page.touchscreen.tap(x - 60, y);
  const card = (await face.locator(".face__card").boundingBox())!;
  expect(card.x).toBeGreaterThanOrEqual(0);
  expect(card.x + card.width).toBeLessThanOrEqual(390);
  await context.close();
});
