import { expect, test, type Page } from "@playwright/test";
import { device, settled, signIn } from "./account";

const bar = (p: Page) => p.getByRole("navigation", { name: "Reading controls" });
const before = (p: Page) => bar(p).getByRole("link", { name: /^Previous in your journey/ });
const after = (p: Page) => bar(p).getByRole("link", { name: /^Next in your journey/ });
const mark = (p: Page) => bar(p).getByRole("button", { name: "Mark complete" });
const search = (p: Page) => p.getByRole("link", { name: "Find anything" });

async function end(page: Page) {
  await expect(bar(page)).toBeAttached();
  await page.evaluate(() => document.fonts.ready);
  // The end of a long text moves on while one scrolls: see reading-path.spec.ts.
  await expect(async () => {
    await page.evaluate(() => scrollTo(0, document.documentElement.scrollHeight));
    await expect(bar(page)).toBeInViewport({ ratio: 0.99, timeout: 500 });
  }).toPass({ timeout: 10_000 });
}

async function start(page: Page, subject: string) {
  await page.goto("/way");
  await page.locator(`[data-go="subject-${subject}"]`).click();
  await expect(page.locator("#pane .stage.now")).toBeVisible();
}

async function result(page: Page, q: string, href: string) {
  await page.getByRole("searchbox").fill(q);
  const a = page.locator(`.search__list > li > a[href="${href}"]`);
  await expect(a).toBeVisible({ timeout: 20000 });
  return { link: a, add: a.locator("..").getByRole("button") };
}

test("a reading leads into an inquiry, then back to a reading, with no automatic credit", async ({ page }) => {
  await start(page, "groups");
  await page.locator(".stage.now").click();
  const inquiry = page.locator('.about .reads a[href="/inquiry/group-laws"]');
  await inquiry.click();
  await expect(page).toHaveURL("/inquiry/group-laws");
  await end(page);
  const left = await before(page).getAttribute("href");
  const right = await after(page).getAttribute("href");
  expect(left).toMatch(/^\/read\//);
  expect(right).toMatch(/^\/read\//);
  await before(page).click();
  await expect(page).toHaveURL(left!);
  await end(page);
  await expect(after(page)).toHaveAttribute("href", "/inquiry/group-laws");
  await expect(after(page)).toHaveAccessibleName(/inquiry.*laws of a group/i);
  await after(page).click();
  await expect(page).toHaveURL("/inquiry/group-laws");
  await end(page);
  await mark(page).click();
  await expect(mark(page)).toHaveAttribute("aria-pressed", "true");
  await expect(after(page)).toHaveAttribute("href", right!);
  await after(page).click();
  await expect(page).toHaveURL(right!);
  await end(page);
  await expect(mark(page)).toHaveAttribute("aria-pressed", "false");
  await expect(before(page)).toHaveAttribute("href", "/inquiry/group-laws");
  await page.goto("/way");
  await expect(page.locator(".bar")).toContainText("1 of");
  await expect(page.locator(".next h2 a")).toHaveAttribute("href", /units-of-a-monoid/);
});

test("a course includes the written treatise, subject and cross-subject works, each at its own URL", async ({ page }) => {
  const { works } = await (await page.request.get("/way-data.json")).json();
  const texts = ["/treatise/bells", "/subject/groups", "/atlas/lists", "/arc/best"];
  for (const href of texts) {
    // The test also runs on the release, which can hold back individual books.
    if (!works.some((w: { href: string }) => w.href === href)) {
      expect(href).toBe("/atlas/lists");
      continue;
    }
    const subject = href === "/arc/best" ? "linear" : "groups";
    await start(page, subject);
    const book = works.find((w: { href: string }) => w.href === href);
    const stage = page.locator("#pane .stage").filter({ hasText: book.p }).filter({ has: page.locator("small", { hasText: book.kind }) });
    await stage.click();
    await page.locator(`.about a[href="${href}"]`).click();
    await expect(page).toHaveURL(href);
    await end(page);
    const earlier = await before(page).getAttribute("href");
    await expect(mark(page)).toHaveAttribute("aria-pressed", "false");
    await mark(page).click();
    await expect(mark(page)).toHaveAttribute("aria-pressed", "true");
    await expect(before(page)).toHaveAttribute("href", earlier!);
    await before(page).click();
    await expect(page).toHaveURL(earlier!);
    await end(page);
    await expect(after(page)).toHaveAttribute("href", href);
    await after(page).click();
    await expect(page).toHaveURL(href);
    await end(page);
    await expect(mark(page)).toHaveAttribute("aria-pressed", "true");
    await page.goto("/way");
    await page.getByText("Manage", { exact: true }).click();
    await page.getByRole("button", { name: "Leave this journey" }).click();
    await expect(page.locator("#main canvas[role]")).toBeVisible();
  }
});

test("a full inquiry without separate readings is part of geometry, including all its chapters", async ({ page }) => {
  await start(page, "geometry");
  await page.locator(".stage").filter({ hasText: "Corners, walls and water" }).click();
  const chapters = page.locator('.about .reads a[href^="/inquiry/polytopes/"]');
  expect(await chapters.count()).toBeGreaterThan(1);
  await page.locator('.about .reads a[href="/inquiry/polytopes"]').click();
  await end(page);
  await expect(after(page)).toHaveAttribute("href", "/inquiry/polytopes/1");
  await after(page).click();
  await expect(page).toHaveURL("/inquiry/polytopes/1");
  await end(page);
  await expect(before(page)).toHaveAttribute("href", "/inquiry/polytopes");
  await expect(after(page)).toHaveAttribute("href", "/inquiry/polytopes/2");
});

for (const width of [390, 1440]) {
  test(`search reads freely and the separate plus adds or undoes a goal without leaving results at ${width}px`, async ({ page }) => {
    await page.setViewportSize({ width, height: 844 });
    await page.goto("/way");
    await search(page).click();
    const sheet = page.getByRole("dialog", { name: "Go to" });
    await expect(sheet.getByRole("searchbox")).toBeFocused();
    const { link, add } = await result(page, "every order once", "/treatise/bells");
    await expect(add).toHaveAccessibleName(/^Add .* to your journey/);
    await link.click();
    await expect(page).toHaveURL("/treatise/bells");
    await end(page);
    await expect(before(page)).toHaveCount(0);
    await page.goBack();
    await expect(sheet.getByRole("searchbox")).toHaveValue("every order once");
    await expect(link).toBeVisible();
    await expect(page.locator("#main canvas[role]")).toBeAttached();
    await add.click();
    await expect(add).toHaveAccessibleName(/^Remove .* from your journey/);
    await expect(sheet.getByRole("searchbox")).toHaveValue("every order once");
    await add.click();
    await expect(add).toHaveAccessibleName(/^Add /);
    await add.click();
    await sheet.getByRole("button", { name: "Close Reference" }).click();
    await expect(page.locator("#main h1")).toHaveText("Every order once");
    await page.reload();
    await expect(page.locator("#main h1")).toHaveText("Every order once");
    await page.goto("/treatise/bells");
    await end(page);
    await expect(before(page)).toBeInViewport();
    await expect(after(page)).toHaveCount(0);
  });
}

test("a proof added through full-text search stays on the path on a second device", async ({ browser }) => {
  test.setTimeout(90000);
  const a = await device(browser);
  const b = await device(browser);
  const who = "proofs" + Date.now();
  await signIn(a, who);
  await search(a).click();
  const href = "/atom/grp.cosets.lagrange.proof-free-action";
  const { link, add } = await result(a, "proof of lagrange theorem", href);
  await add.click();
  await expect(add).toHaveText("✓");
  await link.click();
  await expect(a).toHaveURL(href);
  await end(a);
  await expect(bar(a).getByRole("link", { name: /step 1 of 1/ })).toBeVisible();
  await settled(a);
  await signIn(b, who);
  await b.getByRole("link", { name: "Archē, to the front page" }).click();
  await expect(b.locator(".next h2 a")).toHaveAttribute("href", href);
  await b.getByRole("link", { name: "What next?", exact: true }).click();
  await expect(b).toHaveURL("/next");
  await expect(b.locator("[data-journey] h2 a")).toHaveAttribute("href", href);
  await a.context().close();
  await b.context().close();
});

test("search above a text uses the same formula and spelling search as Find, with Reference below", async ({ page }) => {
  await start(page, "groups");
  await page.locator(".next a.btn").click();
  await expect(bar(page)).toBeAttached();
  await page.evaluate(async () => { await document.fonts.ready; scrollTo(0, 900); });
  const y = await page.evaluate(() => scrollY);
  await page.keyboard.press("Control+k");
  const { link } = await result(page, "lagrnage theorem", "/atom/grp.cosets.lagrange");
  await expect(link).toHaveAttribute("data-leave", "");
  await expect(page.locator(".shelf h1")).toHaveText("Reference");
  await page.keyboard.press("Escape");
  await expect.poll(() => page.evaluate(() => scrollY)).toBe(y);
  await search(page).click();
  await page.getByRole("searchbox").fill("x^2+y^2=z^2");
  await expect(page.locator(".search__list a").first()).toContainText("Pythagorean");
  await page.getByRole("searchbox").press("Enter");
  await expect(page).toHaveURL(/\/atom\//);
  await page.goBack();
  await expect(page.getByRole("searchbox")).toHaveValue("x^2+y^2=z^2");
  await page.keyboard.press("Escape");
  await expect(page.getByRole("dialog", { name: "Go to" })).toHaveCount(0);
  await search(page).click();
  await expect(page.getByRole("searchbox")).toHaveValue("");
  await page.goto("/way");
  await expect(page.locator("#main h1")).toHaveText("Groups");
  await expect(page.locator(".bar")).toContainText("0 of");
});

test("a phone can filter to longer works and open an individual chapter, with the same results on Back", async ({ page }) => {
  await page.setViewportSize({ width: 360, height: 740 });
  await page.goto("/way");
  await search(page).click();
  const href = "/inquiry/polytopes/1";
  const { link, add } = await result(page, "a hundred cuts", href);
  const filter = page.getByRole("combobox", { name: "Filter results" });
  await filter.selectOption("books");
  await expect(page.locator("#hits")).toHaveAttribute("aria-busy", "false");
  await expect(link).toBeInViewport();
  await expect(add).toBeInViewport();
  await add.click();
  await expect(add).toHaveText("✓");
  await link.click();
  await expect(page).toHaveURL(href);
  await end(page);
  await expect(before(page)).toHaveAttribute("href", "/inquiry/polytopes");
  await expect(after(page)).toHaveCount(0);
  await page.goBack();
  await expect(filter).toHaveValue("books");
  await expect(page.getByRole("searchbox")).toHaveValue("a hundred cuts");
  await expect(add).toHaveText("✓");
  await page.keyboard.press("Escape");
  await expect(page.locator("#main h1")).toHaveText("A hundred cuts");
});

test("the masthead is identical from home to a reading and around the library", async ({ page }) => {
  const shape = async (url: string, width: number) => {
    await page.goto(url);
    const head = page.locator(".masthead");
    await expect(head).toBeInViewport();
    await expect(head.locator(".top__home")).toHaveText("Archē");
    await expect(head.getByRole("link", { name: "Find anything" })).toHaveCount(1);
    await expect(head.getByRole("link", { name: "Your account" })).toHaveAttribute("href", "/account");
    await page.setViewportSize({ width, height: 860 });
    return head.evaluate(async (el) => {
      await document.fonts.ready;
      return [el, ...el.querySelectorAll("a, button")].map((node) => {
        const { x, y, width, height } = node.getBoundingClientRect();
        const { color, fontSize, fontFamily, backgroundColor } = getComputedStyle(node);
        return { x, y, width, height, color, fontSize, fontFamily, backgroundColor };
      });
    });
  };
  const urls = ["/way", "/read/dev.grp.foundations.units-of-a-monoid.undo", "/inquiry/group-laws",
    "/atom/grp.cosets.lagrange", "/library", "/map", "/day", "/views/rests-on", "/account", "/next", "/find"];
  for (const width of [390, 1280]) {
    const home = await shape("/", width);
    for (const url of urls) expect(await shape(url, width), url).toEqual(home);
  }
});

test("starting a search low in Reference brings the new answers into view", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto("/way#reference");
  await expect(page.locator(".shelf h1")).toHaveText("Reference");
  const dialog = page.getByRole("dialog", { name: "Go to" });
  await dialog.evaluate((el) => { el.scrollTop = el.scrollHeight; });
  await expect(page.locator(".shelf h1")).not.toBeInViewport();
  const { link, add } = await result(page, "group theory", "/library#grp");
  await expect(link).toBeInViewport();
  await add.click();
  await expect(add).toHaveText("✓");
  await link.click();
  await expect(page).toHaveURL("/library#grp");
  await expect(page.locator(".shelf select")).toHaveValue("groups");
  await expect(page.locator(".shelf h1")).toHaveText("Reference");
  await expect(bar(page)).toHaveCount(0);
  await expect(page.locator('[data-page="/way#to-subject-groups"]')).toBeDisabled();
  await page.goto("/way");
  await expect(page.locator("#main h1")).toHaveText("Groups");
  await expect(page.locator(".bar")).toContainText(/0 of \d{2,} steps/);
  await expect(page.locator(".next a.btn")).toHaveAttribute("href", /^\/read\//);
});

test("what next follows the journey: with two goals, and where a larger text comes", async ({ page }) => {
  const { works } = await (await page.request.get("/way-data.json")).json();
  await page.addInitScript(() => {
    if (localStorage.getItem("arche-next")) return;
    const at = Date.now() - 86_400_000;
    localStorage.setItem("arche-next", JSON.stringify({ v: 1, far: {}, focus: [], began: at, ended: at + 1, goal: "subject:groups", journey: "subject:groups", also: ["subject:linear"] }));
  });
  const both = async () => {
    await page.goto("/next");
    const href = await page.getByRole("region", { name: "Your saved journey" }).getByRole("link", { name: "Read it" }).getAttribute("href");
    await page.getByText("Study settings and practice").click();
    await expect(page.locator(`.next__offers a[href="${href}"]`).first()).toBeVisible();
    return href!;
  };
  const first = await both();
  expect(first).toMatch(/^\/read\//);
  // Everything up to the first larger text is read.
  const seen = new Set<string>();
  for (let href = first; !works.some((w: { href: string }) => w.href === href); ) {
    expect(seen.has(href)).toBe(false);
    seen.add(href);
    expect(seen.size).toBeLessThan(40);
    href = await page.evaluate(async (href) => {
      const { readings } = await (await fetch("/way-data.json")).json();
      const s = JSON.parse(localStorage.getItem("arche-next")!);
      (s.says ??= {})[readings.find((r: { d: string }) => "/read/" + r.d === href).id] = { has: true, at: Date.now() };
      localStorage.setItem("arche-next", JSON.stringify(s));
      return href;
    }, href);
    href = await both();
  }
  const text = page.locator(".next__offers", { hasText: "This comes next on your journey." });
  await text.getByRole("button", { name: "I have read this" }).click();
  const then = await both();
  expect(seen.has(then)).toBe(false);
  expect(works.some((w: { href: string }) => w.href === then && seen.has(then))).toBe(false);
});
