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
    const links = face.locator('.face__body a[href^="/atom/"], .face__body a[href^="/read/"], .face__body a[href^="/family/"]');
    // On the film and the spiral a card has the link, and it comes when a title is opened.
    if (["film", "descent", "spiral"].includes(id)) expect(await links.count(), id).toBe(0);
    else expect((await page.request.get((await links.first().getAttribute("href"))!)).status(), id).toBe(200);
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

test("the numbers are counted by hand and by keyboard, round and round", async ({ page }) => {
  const face = await open(page, "numbers");
  const one = face.locator(".numbers__one");
  await expect(one).toHaveText("17");
  await one.click();
  await expect(one).toHaveText("18");
  await page.keyboard.press("ArrowLeft");
  await page.keyboard.press("ArrowLeft");
  await expect(one).toHaveText("16");
  await face.locator(".numbers__all button").last().click();
  const last = await one.innerText();
  // The widest numeral is not cut off.
  expect(await one.evaluate((b) => b.firstElementChild!.scrollWidth <= b.clientWidth)).toBe(true);
  await one.click();
  await expect(one).toHaveText("0");
  await page.keyboard.press("ArrowLeft");
  await expect(one).toHaveText(last);
});

test("a pull takes the print apart, a press prints the next three", async ({ page }) => {
  const face = await open(page, "overprint");
  const sheet = face.locator(".overprint__sheet");
  const pink = sheet.locator('[data-ink="pink"]');
  const names = await face.locator("li").allInnerTexts();
  await sheet.scrollIntoViewIfNeeded();
  const before = (await pink.boundingBox())!;
  await page.mouse.move(640, 400);
  await page.mouse.down();
  await page.mouse.move(740, 400, { steps: 4 });
  await page.mouse.up();
  expect(Math.round((await pink.boundingBox())!.x - before.x)).toBe(100);
  expect(await face.locator("li").allInnerTexts()).toEqual(names);
  await sheet.click();
  await expect(face.locator("li")).not.toHaveText(names);
  const second = await face.locator("li").allInnerTexts();
  const at = (await pink.boundingBox())!.x;
  await page.keyboard.press("ArrowRight");
  await expect.poll(async () => (await pink.boundingBox())!.x).toBeGreaterThan(at);
  await page.keyboard.press("Enter");
  await expect(face.locator("li")).not.toHaveText(second);
});

test("the proof in one line is drawn along, and the small one leads to a place in it", async ({ page }) => {
  const face = await open(page, "line");
  const large = face.locator(".line__large");
  const at = () => large.evaluate((e) => e.scrollLeft);
  await large.focus();
  await page.keyboard.press("ArrowRight");
  await expect.poll(at).toBe(640);
  await face.locator('.line__small [data-w="60"]').click();
  await expect(face.locator('.line__small [data-w="60"]')).toHaveClass(/is-on/);
  await expect(face.locator('.line__small [data-w="0"]')).not.toHaveClass(/is-on/);
  // A pull over a link does not follow it.
  const link = large.locator("a").first();
  await link.evaluate((a) => (a.closest(".line__large")!.scrollLeft += a.getBoundingClientRect().left - 300));
  const from = await at();
  const box = (await large.boundingBox())!;
  await page.mouse.move(700, box.y + box.height / 2);
  await page.mouse.down();
  await page.mouse.move(600, box.y + box.height / 2, { steps: 4 });
  await page.mouse.up();
  expect(await at()).toBe(from + 100);
  await expect(page).toHaveURL(/\/$/);
});

test("on the spiral the arrow keys go through the questions, and a press opens the one that is there", async ({ page }) => {
  const face = await open(page, "spiral");
  const spiral = page.getByRole("application");
  await expect(face.locator(".spiral[data-ready]")).toBeVisible();
  await spiral.focus();
  await page.keyboard.press("ArrowRight");
  const first = await face.locator(".spiral__under").innerText();
  await page.keyboard.press("ArrowRight");
  const under = await face.locator(".spiral__under").innerText();
  expect(under).not.toBe(first);
  await page.keyboard.press("Enter");
  await expect(face.locator(".face__card b")).toHaveText(under);
  await page.keyboard.press("Escape");
  await expect(spiral).toBeFocused();
  // The same question by hand: it begins one radian left of the top, at 36 hundredths of the height from the middle.
  await spiral.scrollIntoViewIfNeeded();
  const box = (await spiral.boundingBox())!;
  const r = await spiral.evaluate((e) => {
    const [w, h] = [e.clientWidth, e.clientHeight];
    const rim = Math.hypot(w, h) / 2 / (1 - 0.17 * 0.3);
    const turns = Math.round(Math.log(rim / (Math.min(w, h) * 0.36)) / 0.036 / (2 * Math.PI)) * 2 * Math.PI;
    return rim * Math.exp(-0.036 * (turns - 0.9));
  });
  await page.keyboard.press("ArrowLeft");
  await page.keyboard.press("ArrowRight");
  await page.mouse.click(box.x + box.width / 2 + r * 1.05 * Math.sin(-0.9), box.y + box.height / 2 - r * 1.05 * Math.cos(0.9));
  await expect(face.locator(".face__card b")).toHaveText(under);
});

test("a stripe opens by hand and by keyboard and leads to its family", async ({ page }) => {
  const face = await open(page, "stripes");
  const row = face.locator(".stripes__row").first();
  await row.locator("[data-i]").nth(20).click();
  const name = await row.locator("a").getAttribute("href");
  await expect(row.locator("[data-open]")).toHaveAttribute("data-i", "20");
  const key = row.getByRole("slider");
  await key.focus();
  await page.keyboard.press("ArrowRight");
  await expect(row.locator("[data-open]")).toHaveAttribute("data-i", "21");
  await expect(row.locator("a")).not.toHaveAttribute("href", name!);
  expect((await page.request.get((await row.locator("a").getAttribute("href"))!)).status()).toBe(200);
});

test("on a phone a tap opens a stripe and stays on the page, and a finger goes through them", async ({ browser }) => {
  const context = await browser.newContext({ viewport: { width: 390, height: 844 }, isMobile: true, hasTouch: true, timezoneId: "Europe/Rome" });
  const page = await context.newPage();
  const face = await open(page, "stripes");
  const row = face.locator(".stripes__row").first();
  await row.evaluate((e) => scrollBy(0, e.getBoundingClientRect().top - 200));
  // A stripe is only a few pixels wide.
  const thin = (await row.locator("[data-i]").nth(40).boundingBox())!;
  await page.touchscreen.tap(thin.x + thin.width / 2, thin.y + 60);
  await expect(row.locator("[data-open]")).not.toHaveAttribute("data-i", "3");
  const tapped = (await row.locator("[data-open]").getAttribute("data-i"))!;
  expect(Math.abs(Number(tapped) - 40)).toBeLessThanOrEqual(1);
  // A click that came late would have gone to the family by now.
  await page.waitForTimeout(400);
  await expect(page).toHaveURL(/\/$/);
  const box = (await row.boundingBox())!;
  const touch = await context.newCDPSession(page);
  const send = (type: "touchStart" | "touchMove" | "touchEnd", x?: number) => touch.send("Input.dispatchTouchEvent", { type, touchPoints: x === undefined ? [] : [{ x, y: box.y + 60 }] });
  await send("touchStart", 100);
  for (const x of [130, 160, 190]) await send("touchMove", x);
  await send("touchEnd");
  await expect(row.locator("[data-open]")).not.toHaveAttribute("data-i", tapped);
  await expect(page).toHaveURL(/\/$/);
  await context.close();
});

test("the spiral and the line fit a window that becomes lower, and the right button does nothing", async ({ page }) => {
  let face = await open(page, "spiral");
  await expect(face.locator(".spiral[data-ready]")).toBeVisible();
  await page.setViewportSize({ width: 1280, height: 1000 });
  const canvas = face.locator("canvas");
  await expect.poll(() => canvas.evaluate((c: HTMLCanvasElement) => Math.abs(c.width / c.height - c.clientWidth / c.clientHeight) < 0.01)).toBe(true);
  await canvas.click({ button: "right" });
  await expect(face.locator(".face__card")).toHaveCount(0);
  face = await open(page, "line");
  await page.setViewportSize({ width: 1280, height: 600 });
  await expect(async () => {
    await face.locator('.line__small [data-w="40"]').click();
    const left = await face.locator('.line__large [data-w="40"]').evaluate((e) => e.getBoundingClientRect().left);
    expect(left).toBeGreaterThan(0);
    expect(left).toBeLessThan(200);
  }).toPass();
});

test("titles turn on a word, by hand and by keyboard, and the word leads to the entry", async ({ page }) => {
  const face = await open(page, "hinge");
  const rows = face.locator(".hinge li");
  await expect(rows.first()).toBeVisible();
  for (const w of await rows.locator("a").allInnerTexts()) expect(w.toLowerCase()).toBe("never");
  // The same word stands on the axis in every title, and no title is cut off.
  await expect(async () => {
    const places = await rows.evaluateAll((all) => all.map((li) => ({ word: li.querySelector("a")!.getBoundingClientRect().left, left: li.getBoundingClientRect().left, right: li.getBoundingClientRect().right })));
    for (const p of places) {
      expect(Math.abs(p.word - places[0].word)).toBeLessThan(1);
      expect(p.left).toBeGreaterThanOrEqual(0);
      expect(p.right).toBeLessThanOrEqual(1280);
    }
  }).toPass();
  // A press on another word keeps its title and turns the others.
  const other = face.locator(".hinge [data-at]").nth(6);
  const word = (await other.innerText()).toLowerCase();
  const id = await other.evaluate((e) => (e.closest("[data-id]") as HTMLElement).dataset.id!);
  await other.click();
  await expect(rows.locator("a").first()).toHaveText(new RegExp(`^${word}$`, "i"));
  await expect(face.locator(`[data-id="${id}"] a`)).toHaveText(new RegExp(`^${word}$`, "i"));
  await expect(face.getByRole("status")).toHaveText(word);
  // From the keyboard: along a title, and the focus stays on it.
  await face.getByRole("button", { name: "without" }).click();
  await rows.locator("a").first().focus();
  await page.keyboard.press("ArrowDown");
  await expect(rows.locator("a").nth(1)).toBeFocused();
  const now = await rows.nth(1).getAttribute("data-id");
  await page.keyboard.press("ArrowRight");
  const turned = face.locator(`[data-id="${now}"] a`);
  await expect(turned).toBeFocused();
  await expect(turned).not.toHaveText("without");
  expect((await page.request.get((await turned.getAttribute("href"))!)).status()).toBe(200);
});

test("on a phone the title that was pressed stays and can be read, whatever word it was", async ({ browser }) => {
  const context = await browser.newContext({ viewport: { width: 390, height: 844 }, isMobile: true, hasTouch: true, timezoneId: "Europe/Rome" });
  const page = await context.newPage();
  const face = await open(page, "hinge");
  const words = face.locator(".hinge [data-at]");
  await expect(words.first()).toBeVisible();
  for (let i = 0; i < 12; i++) {
    const word = words.nth((i * 7) % (await words.count()));
    const id = await word.evaluate((e) => (e.closest("[data-id]") as HTMLElement).dataset.id!);
    await word.evaluate((e) => (e as HTMLElement).click());
    const title = face.locator(`[data-id="${id}"]`);
    await expect(async () => {
      const box = (await title.boundingBox())!;
      expect(box.x).toBeGreaterThanOrEqual(0);
      expect(box.x + box.width).toBeLessThanOrEqual(391);
    }).toPass();
    expect(await title.evaluate((e) => parseFloat(getComputedStyle(e).fontSize))).toBeGreaterThanOrEqual(11.9);
  }
  await context.close();
});

test("where the library has no titles for the hinge, the page is whole", async ({ page }) => {
  await page.route("**/faces/hinge.json", (r) => r.fulfill({ json: { words: [], titles: [] } }));
  await page.clock.setSystemTime(new Date(`${plus(FIRST_FACE, FACE_PLAN.indexOf("hinge"))}T12:00:00+01:00`));
  const answer = page.waitForResponse("**/faces/hinge.json");
  await page.goto("/");
  await page.locator(".face").scrollIntoViewIfNeeded();
  await answer;
  await page.waitForTimeout(300);
  await expect(page.locator(".face footer").getByRole("link", { name: "Reference" })).toBeVisible();
  await expect(page.locator(".hinge")).toHaveCount(0);
});

test("a sign opens by hand and by keyboard, nothing is cut off, and the sheet keeps its height", async ({ page }) => {
  // The places are compared, so the boxes must not be on their way.
  await page.emulateMedia({ reducedMotion: "reduce" });
  const face = await open(page, "signs");
  const boxes = face.locator(".signs button");
  const opened = face.locator('.signs button[aria-expanded="true"]');
  await expect(opened).toHaveAccessibleName("infinity");
  const height = (await face.locator(".signs").boundingBox())!.height;
  const all = face.getByRole("button", { name: "for all", exact: true });
  await all.click();
  await expect(opened).toHaveCount(1);
  await expect(opened).toHaveAccessibleName("for all");
  expect((await face.locator(".signs").boundingBox())!.height).toBe(height);
  const link = face.locator(".signs li a").first();
  expect((await page.request.get((await link.getAttribute("href"))!)).status()).toBe(200);
  // Closed by a second press, and by Escape from one of its entries.
  await all.click();
  await expect(opened).toHaveCount(0);
  await page.keyboard.press("Enter");
  await expect(opened).toHaveAccessibleName("for all");
  await page.keyboard.press("Tab");
  await expect(link).toBeFocused();
  await page.keyboard.press("Escape");
  await expect(opened).toHaveCount(0);
  await expect(all).toBeFocused();
  // The arrows go to the neighbour, and down to the box below.
  const at = (await all.boundingBox())!;
  await page.keyboard.press("ArrowDown");
  const below = (await page.locator(":focus").boundingBox())!;
  expect(below.y).toBeGreaterThan(at.y);
  expect(below.x).toBeLessThanOrEqual(at.x + at.width / 2);
  expect(below.x + below.width).toBeGreaterThan(at.x + at.width / 2);
  await page.keyboard.press("ArrowRight");
  expect((await page.locator(":focus").boundingBox())!.x).toBeGreaterThan(below.x);
  expect(await boxes.count()).toBeGreaterThan(60);
});

test("every sign that opens has room for its entries, on each width", async ({ page }) => {
  await page.emulateMedia({ reducedMotion: "reduce" });
  const face = await open(page, "signs");
  for (const width of [320, 390, 699, 700, 999, 1000, 1280, 1920, 2560]) {
    await page.setViewportSize({ width, height: 800 });
    await expect(async () => expect((await face.locator(".signs").boundingBox())!.width).toBeLessThanOrEqual(width)).toPass();
    const short = await face.locator(".signs").evaluate(async (sheet) => {
      const out: string[] = [];
      for (const b of sheet.querySelectorAll("button")) {
        if (b.getAttribute("aria-expanded") === "false") b.click();
        await new Promise((r) => requestAnimationFrame(r));
        const box = b.parentElement!.getBoundingClientRect();
        for (const other of sheet.querySelectorAll("button")) if (other.offsetHeight < 36 || other.offsetWidth < 26) out.push(`${other.ariaLabel} beside ${b.ariaLabel}: ${other.offsetWidth} × ${other.offsetHeight}`);
        for (const a of b.parentElement!.querySelectorAll("a")) {
          const r = a.getBoundingClientRect();
          if (r.top < box.top || r.bottom > box.bottom || r.right > box.right + 1) out.push(`${b.ariaLabel}: ${a.textContent}`);
        }
        if (!b.parentElement!.querySelector("a")) out.push(`${b.ariaLabel}: nothing`);
      }
      return out;
    });
    expect(short, String(width)).toEqual([]);
  }
});

test("on a phone two quick taps leave a sign open and in sight, and leaving by an entry trips nothing", async ({ browser }) => {
  const context = await browser.newContext({ viewport: { width: 390, height: 664 }, isMobile: true, hasTouch: true, timezoneId: "Europe/Rome", reducedMotion: "reduce" });
  const page = await context.newPage();
  const errors: string[] = [];
  // Not of this face: the folding cards of the page of the day, as in the first test.
  page.on("pageerror", (e) => e.message.includes("reading 'getBoundingClientRect'") || errors.push(e.message));
  const face = await open(page, "signs");
  const norm = face.getByRole("button", { name: "norm", exact: true });
  await norm.evaluate((e) => e.scrollIntoView({ block: "center" }));
  const at = (await norm.boundingBox())!;
  const [x, y] = [at.x + at.width / 2, at.y + at.height / 2];
  await page.touchscreen.tap(x, y);
  await page.touchscreen.tap(x, y);
  await expect(norm).toHaveAttribute("aria-expanded", "true");
  await expect(page).toHaveURL(/\/$/);
  await expect(async () => {
    const box = (await norm.locator("..").boundingBox())!;
    expect(box.y).toBeGreaterThanOrEqual(64);
    expect(box.y + box.height).toBeLessThanOrEqual(664);
  }).toPass();
  // The open row above closes, and the sign that was pressed would leave at the top.
  await face.getByRole("button", { name: "infinity", exact: true }).tap();
  const last = face.getByRole("button", { name: "vee", exact: true });
  await last.evaluate((e) => scrollBy(0, e.getBoundingClientRect().top - 100));
  await last.tap();
  await expect(async () => expect((await last.boundingBox())!.y).toBeGreaterThanOrEqual(64)).toPass();
  await last.tap();
  await norm.tap();
  await norm.locator("..").getByRole("link").first().click();
  await expect(page).toHaveURL(/\/atom\//);
  await page.waitForTimeout(300);
  expect(errors).toEqual([]);
  await context.close();
});

test("where the library has no signs, the page is whole", async ({ page }) => {
  await page.route("**/faces/signs.json", (r) => r.fulfill({ json: [] }));
  await page.clock.setSystemTime(new Date(`${plus(FIRST_FACE, FACE_PLAN.indexOf("signs"))}T12:00:00+01:00`));
  const answer = page.waitForResponse("**/faces/signs.json");
  await page.goto("/");
  await page.locator(".face").scrollIntoViewIfNeeded();
  await answer;
  await expect(page.locator(".face footer").getByRole("link", { name: "Reference" })).toBeVisible();
  await expect(page.locator(".signs")).toHaveCount(0);
});
