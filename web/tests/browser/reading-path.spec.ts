import { expect, test, type Page } from "@playwright/test";
import { device, settled, signIn } from "./account";

const controls = (page: Page) => page.getByRole("navigation", { name: "Reading controls" });
const complete = (page: Page) => controls(page).getByRole("button", { name: "Mark complete" });
const next = (page: Page) => controls(page).getByRole("link", { name: /^Next in your journey/ });
const previous = (page: Page) => controls(page).getByRole("link", { name: /^Previous in your journey/ });
const account = (page: Page) => page.getByRole("button", { name: "Your journey and account" });
const read = (page: Page) => page.getByRole("link", { name: "Read", exact: true });

async function end(page: Page) {
  // Wait for the text and the reader's saved plan before measuring the page.
  await expect(controls(page)).toBeAttached();
  await page.evaluate(() => document.fonts.ready);
  // A part of a long text gets its real height only when it comes near the screen, so the end moves
  // on while one scrolls. Go there until one has arrived, as a reader does.
  await expect(async () => {
    await page.evaluate(() => window.scrollTo(0, document.documentElement.scrollHeight));
    await expect(controls(page)).toBeInViewport({ ratio: 0.99, timeout: 500 });
  }).toPass({ timeout: 10_000 });
}

async function start(page: Page) {
  await page.goto("/way");
  await page.locator('[data-go="subject-groups"]').click();
  const first = await read(page).getAttribute("href");
  await read(page).click();
  await expect(page).toHaveURL(first!);
  await expect(page.locator("main.page--reading article").first()).toBeVisible();
  await expect(controls(page).getByRole("link", { name: /step 1 of/ })).toBeAttached();
  return first!;
}

test("Read opens the actual text and only an explicit, reversible mark advances the journey", async ({ page }) => {
  const first = await start(page);
  await expect(controls(page)).not.toBeInViewport();
  await expect(previous(page)).toHaveCount(0);
  await expect(page.getByText("Before you move on", { exact: true })).toBeAttached();
  await page.evaluate(() => window.scrollTo(0, 900));
  await expect(controls(page)).not.toBeInViewport();
  await page.evaluate(() => window.scrollBy(0, -180));
  await expect(controls(page)).toBeInViewport();
  await page.evaluate(() => window.scrollBy(0, 160));
  await expect(controls(page)).not.toBeInViewport();
  await end(page);
  const second = await next(page).getAttribute("href");
  await next(page).click();
  await expect(page).toHaveURL(second!);
  await expect(controls(page)).not.toBeInViewport();
  await expect(previous(page)).toHaveAttribute("href", first);
  await account(page).click();
  await expect(page.getByRole("navigation", { name: "Journey and account" })).toContainText("0 of");
  await page.keyboard.press("Escape");
  await end(page);
  await previous(page).click();
  await expect(page).toHaveURL(first);
  await end(page);
  await complete(page).click();
  await expect(complete(page)).toHaveAttribute("aria-pressed", "true");
  await expect(page).toHaveURL(first);
  await page.reload();
  await end(page);
  await expect(complete(page)).toHaveAttribute("aria-pressed", "true");
  await complete(page).click();
  await expect(complete(page)).toHaveAttribute("aria-pressed", "false");
  await complete(page).click();
  await account(page).click();
  const panel = page.getByRole("navigation", { name: "Journey and account" });
  await expect(panel).toContainText("1 of");
  await panel.getByRole("link", { name: /Your journey/ }).click();
  await expect(page).toHaveURL("/way#journey");
  await expect(read(page)).toHaveAttribute("href", second!);
  await page.goto("/next");
  await expect(page.locator("[data-journey] h2 a")).toHaveAttribute("href", second!);
});

test("on narrow screens the controls clear the pencil, the header and the edge, and yield to writing", async ({ page }) => {
  await start(page);
  await end(page);
  await next(page).click();
  await expect(previous(page)).toBeAttached();
  const pencil = page.getByRole("button", { name: "Write on this page" });
  await expect(pencil).toBeVisible();
  for (const width of [320, 360, 375, 381, 390, 412, 460, 480, 570, 571, 720, 768, 860, 999, 1000, 1440]) {
    await page.setViewportSize({ width, height: 812 });
    // Let the browser lay out this width before scrolling to its new end.
    await page.evaluate(() => new Promise<void>((done) => requestAnimationFrame(() => requestAnimationFrame(() => done()))));
    await end(page);
    const bar = (await controls(page).boundingBox())!;
    const pen = (await pencil.boundingBox())!;
    expect(bar.x + bar.width, `${width}px, pencil`).toBeLessThan(pen.x);
    for (const button of await controls(page).locator("a, button").all()) {
      const box = (await button.boundingBox())!;
      expect(Math.min(box.width, box.height)).toBeGreaterThanOrEqual(44);
      expect(box.x + box.width, `${width}px, last control`).toBeLessThanOrEqual(bar.x + bar.width);
    }
    const contents = page.getByRole("button", { name: "Contents" });
    if (await contents.isVisible()) {
      const c = (await contents.boundingBox())!;
      const map = (await page.locator(".page-tools .top__map").first().boundingBox())!;
      expect(c.x + c.width, `${width}px, contents`).toBeLessThanOrEqual(map.x);
      expect(c.y, `${width}px, header`).toBeGreaterThanOrEqual((await account(page).boundingBox())!.y + 44 - await page.evaluate(() => scrollY));
    }
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(width);
  }
  await pencil.click();
  await expect(page.getByRole("toolbar", { name: "Writing" })).toBeVisible();
  await expect(controls(page)).toBeHidden();
  await page.getByRole("button", { name: "Done writing" }).click();
  await expect(controls(page)).toBeInViewport();
});

test("immersive texts show only the home mark which scrolls away with the page", async ({ page }) => {
  // Even the short inquiry introduction needs room to scroll in this check.
  const viewport = page.viewportSize()!;
  await page.setViewportSize({ width: viewport.width, height: Math.min(viewport.height, 720) });
  for (const url of ["/subject/linear", "/treatise/bells", "/arc/best", "/inquiry/polytopes", "/inquiry/polytopes/1"]) {
    await page.goto(url);
    const header = page.locator(".masthead");
    await expect(header.locator("a, button")).toHaveCount(1);
    await expect(header.getByRole("link", { name: /Archē/ })).toHaveAttribute("href", "/");
    await expect(header).toBeInViewport();
    await end(page);
    expect(await page.evaluate(() => scrollY), url).toBeGreaterThan(65);
    await expect(header, url).not.toBeInViewport();
  }
});

test("an old bookmark leads to the text, and higher pages have independent marks", async ({ page }) => {
  const { readings } = await (await page.request.get("/way-data.json")).json();
  await page.goto("/way#read-1");
  await expect(page).toHaveURL("/read/" + readings[1].d);
  await page.goto("/way#subject-groups");
  await page.getByRole("link", { name: "Read the introduction to Groups" }).click();
  await expect(page).toHaveURL("/subject/groups");
  await end(page);
  await expect(next(page)).toHaveCount(0);
  await complete(page).click();
  await page.goto("/way#subject-groups");
  await page.locator(".chapters details[open] .inquiry").first().click();
  await expect(page).toHaveURL(/\/inquiry\//);
  await end(page);
  await expect(complete(page)).toHaveAttribute("aria-pressed", "false");
  await complete(page).click();
  await page.reload();
  await end(page);
  await expect(complete(page)).toHaveAttribute("aria-pressed", "true");
  await start(page);
  await expect(complete(page)).toHaveAttribute("aria-pressed", "false");
});

test("a journey can end with entries, with a way back and no spurious next step", async ({ page }) => {
  const { entries } = await (await page.request.get("/way-data.json")).json();
  const goal = entries.find((e: unknown[]) => !e[4] && !(e[5] as number[]).length && (e[6] as number[]).length === 1);
  const first = "/atom/" + entries[goal[6][0]][0];
  const last = "/atom/" + goal[0];
  await page.goto("/way#atom-" + goal[0]);
  await page.locator("[data-go]").first().click();
  await expect(page.locator(".bar")).toContainText("0 of 2");
  await expect(page.locator(".tree .stage")).toHaveCount(2);
  await page.locator(".next a.btn").click();
  await expect(page).toHaveURL(first);
  await end(page);
  await expect(previous(page)).toHaveCount(0);
  await expect(next(page)).toHaveAttribute("href", last);
  await complete(page).click();
  await next(page).click();
  await expect(page).toHaveURL(last);
  await end(page);
  await expect(previous(page)).toHaveAttribute("href", first);
  await expect(next(page)).toHaveCount(0);
  await complete(page).click();
  await controls(page).getByRole("link", { name: /Your journey/ }).click();
  await expect(page.locator(".next h2")).toHaveText("You are there");
  await expect(page.locator(".bar")).toContainText("2 of 2");
  await expect(page.locator(".tree .stage.has")).toHaveCount(2);
  await page.locator(".tree .stage.has").last().click();
  await page.getByRole("button", { name: "Mark stage incomplete" }).click();
  await expect(page.locator(".bar")).toContainText("1 of 2");
});

test("marks on the text reach the signed-in homepage and What next on a second device", async ({ browser }) => {
  const a = await device(browser);
  const b = await device(browser);
  const who = "read" + Date.now();
  await signIn(a, who);
  await a.getByRole("link", { name: "Archē, to the front page" }).click();
  await a.locator('[data-go="subject-groups"]').click();
  await read(a).click();
  await end(a);
  const second = await next(a).getAttribute("href");
  await complete(a).click();
  await expect(complete(a)).toHaveAttribute("aria-pressed", "true");
  await settled(a);
  await b.setViewportSize({ width: 390, height: 844 });
  await signIn(b, who);
  await b.getByRole("link", { name: "Archē, to the front page" }).click();
  await expect(read(b)).toHaveAttribute("href", second!, { timeout: 20000 });
  await expect(b.locator(".bar")).toContainText("1 of");
  await b.goto("/next");
  await expect(b.locator("[data-journey] h2 a")).toHaveAttribute("href", second!);
});

test("opening and closing a tree stage by keyboard keeps the next reading within reach", async ({ page }) => {
  await page.goto("/way");
  await page.locator('[data-go="subject-groups"]').click();
  const first = await read(page).getAttribute("href");
  const stage = page.locator(".stage.now");
  await stage.focus();
  await page.keyboard.press("Enter");
  await expect(page.locator(".about")).toBeFocused();
  await expect(page.locator(".about .reads a").first()).toHaveAttribute("href", first!);
  await page.keyboard.press("Tab");
  await expect(page.getByRole("button", { name: "Close stage" })).toBeFocused();
  await page.keyboard.press("Enter");
  await expect(stage).toBeFocused();
  await expect(read(page)).toHaveAttribute("href", first!);
});

test("a shared plan skips a resting subject and keeps the previous item after marking complete", async ({ page }) => {
  await page.goto("/way#subjects");
  for (const id of ["groups", "linear", "analysis"]) await page.locator(`[data-pick="subject-${id}"]`).click();
  await page.locator("[data-together]").click();
  await page.locator('[data-rest="subject-linear"]').click();
  const first = await read(page).getAttribute("href");
  await read(page).click();
  await end(page);
  await expect(previous(page)).toHaveCount(0);
  const mark = complete(page);
  await mark.click();
  await expect(mark).toHaveAttribute("aria-pressed", "true");
  const second = await next(page).getAttribute("href");
  await next(page).click();
  await expect(page).toHaveURL(second!);
  await expect(previous(page)).toHaveAttribute("href", first!);
  await page.goto("/next");
  const card = page.locator("[data-journey]");
  await expect(card.locator("h2 a")).toHaveAttribute("href", second!);
  await expect(card.locator("li").nth(1)).toContainText("Resting");
});

for (const width of [320, 390, 1440]) {
  test(`the account tree opens beside a text and can take you to another reading at ${width}px`, async ({ page }) => {
    await page.setViewportSize({ width, height: 844 });
    const first = await start(page);
    const second = await next(page).getAttribute("href");
    await account(page).click();
    const panel = page.getByRole("navigation", { name: "Journey and account" });
    const tree = panel.getByRole("group", { name: "Journey tree" });
    const stage = tree.locator(".stage.now");
    await expect(stage).toBeInViewport({ ratio: 0.99 });
    await expect(tree).toBeInViewport({ ratio: 0.99 });
    expect((await tree.boundingBox())!.height).toBeGreaterThan(400);
    await stage.hover();
    await expect(page.getByRole("tooltip")).toHaveText(await stage.locator("b").innerText());
    await stage.click();
    await expect(page).toHaveURL(first);
    await expect(tree.locator('[aria-current="page"]')).toHaveAttribute("href", first);
    await expect(panel.locator('a[href="/inquiry/group-laws"]')).toContainText(/inquiry/i);
    await tree.locator(`a[href="${second}"]`).click();
    await expect(page).toHaveURL(second!);
    await account(page).click();
    await expect(tree.locator(".stage.here")).toBeInViewport();
    await expect(panel).toContainText("0 of");
    await page.keyboard.press("Escape");
    await expect(panel).toHaveCount(0);
    await expect(account(page)).toBeFocused();
  });
}

test("the account overview locates a stage without leaving a combined journey", async ({ page }) => {
  await page.goto("/way#subjects");
  for (const id of ["groups", "linear"]) await page.locator(`[data-pick="subject-${id}"]`).click();
  await page.locator("[data-together]").click();
  const next = await read(page).getAttribute("href");
  const title = await page.locator("#pane .stage.now b").innerText();
  await account(page).click();
  const tree = page.getByRole("group", { name: "Journey tree" });
  await expect(tree.locator(".stage.now b")).toHaveText(title);
  const number = await tree.locator(".stage").count();
  const whole = tree.getByRole("button", { name: "Whole tree" });
  await whole.click();
  const buds = tree.locator(".mini [role=button]");
  await expect(buds).toHaveCount(number);
  const bud = tree.locator(".mini [tabindex='0']");
  // Its name also says how far one has come.
  await expect(bud).toHaveAccessibleName(`${title}, next`);
  await bud.hover();
  await expect(page.getByRole("tooltip")).toHaveText(title);
  await bud.click();
  await expect(tree.locator(".stage[aria-pressed=true] b")).toHaveText(title);
  await expect(tree.locator(`a[href="${next}"]`)).toBeVisible();
  await tree.getByRole("button", { name: "Close stage" }).click();
  await whole.click();
  await tree.getByRole("button", { name: "My place" }).click();
  await expect(tree.locator(".stage.now")).toBeInViewport();
  await account(page).click();
  await expect(tree).toHaveCount(0);
  await expect(read(page)).toHaveAttribute("href", next!);
});

test("arrow keys move through the panel and Escape closes one level at a time", async ({ page }) => {
  await start(page);
  await account(page).click();
  const tree = page.getByRole("group", { name: "Journey tree" });
  const first = tree.locator(".stage.now");
  await first.focus();
  await page.keyboard.press("ArrowUp");
  await expect(tree.locator(".stage").nth(1)).toBeFocused();
  await page.keyboard.press("Home");
  await expect(first).toBeFocused();
  await page.keyboard.press("Tab");
  await expect(tree.getByRole("button", { name: "Whole tree" })).toBeFocused();
  await page.keyboard.press("Enter");
  await page.keyboard.press("Shift+Tab");
  await expect(tree.locator(".mini [tabindex='0']")).toBeFocused();
  await page.keyboard.press("Enter");
  await expect(tree.getByRole("button", { name: "Close stage" })).toBeFocused();
  await page.keyboard.press("Escape");
  await expect(first).toBeFocused();
  await page.keyboard.press("Escape");
  await expect(account(page)).toBeFocused();
  await expect(tree).toHaveCount(0);
});

test("short landscape screens show the stage and its first reading side by side", async ({ page }) => {
  await page.setViewportSize({ width: 568, height: 320 });
  await start(page);
  await end(page);
  const icon = (await account(page).boundingBox())!;
  const toggle = () => page.touchscreen.tap(icon.x + icon.width / 2, icon.y + icon.height / 2);
  await toggle();
  const tree = page.getByRole("group", { name: "Journey tree" });
  await expect(controls(page)).toBeHidden();
  await expect(page.getByRole("button", { name: "Write on this page" })).toBeHidden();
  const current = tree.locator(".stage.now");
  await current.tap();
  const reading = tree.locator('a[aria-current="page"]');
  await expect(reading).toBeInViewport({ ratio: 0.9 });
  const stage = (await current.boundingBox())!;
  expect(stage.x + stage.width).toBeLessThan((await reading.boundingBox())!.x);
  await toggle();
  await expect(tree).toHaveCount(0);
  await expect(controls(page)).toBeInViewport();
  const second = await next(page).getAttribute("href");
  await next(page).tap();
  await expect(page).toHaveURL(second!);
  await expect(previous(page)).toBeAttached();
  await toggle();
  await tree.locator(".stage.here").tap();
  await expect(reading).toHaveAttribute("href", second!);
  await expect(reading).toBeInViewport({ ratio: 0.99 });
  await page.setViewportSize({ width: 390, height: 844 });
  await expect(reading).toBeInViewport({ ratio: 0.99 });
  await page.setViewportSize({ width: 568, height: 320 });
  await expect(reading).toBeInViewport({ ratio: 0.99 });
});
