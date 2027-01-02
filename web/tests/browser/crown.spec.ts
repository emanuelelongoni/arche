import { expect, test, type Page } from "@playwright/test";

type Crown = { anchors(): { key: string; x: number; y: number }[]; told: { text: string; x: number; y: number; alpha: number }[]; middle: number | null; raf: number };
const crown = <T>(page: Page, f: (c: Crown) => T) => page.evaluate(`(${f.toString()})(window.crown)`) as Promise<T>;
/** Until nothing moves. */
const still = async (page: Page) => {
  await page.waitForFunction(() => !!(window as unknown as { crown?: Crown }).crown);
  await expect.poll(() => crown(page, (c) => c.raf), { timeout: 15_000 }).toBe(0);
};
const level = (page: Page, name: string) => page.getByRole("navigation", { name: "How near" }).getByRole("button", { name, exact: true });
const said = (page: Page) => page.getByRole("complementary", { name: "What is chosen" });

test("every subject has its name on the first page, on a screen and on a phone", async ({ browser }) => {
  for (const viewport of [{ width: 1440, height: 900 }, { width: 390, height: 844 }]) {
    const page = await browser.newPage({ viewport });
    await page.goto("/map");
    await still(page);
    const names = await crown(page, (c) => c.told.filter((t) => t.alpha > 0.9).map((t) => t.text));
    expect(names).toHaveLength(16);
    // The scale of levels fits, so that all of them can be reached.
    const bar = page.getByRole("navigation", { name: "How near" });
    expect(await bar.evaluate((n) => n.scrollWidth - n.clientWidth)).toBeLessThanOrEqual(1);
    await page.close();
  }
});

test("each level is one press away", async ({ page }) => {
  test.slow();
  await page.goto("/map");
  await still(page);
  for (const name of ["Inquiries", "Readings", "Subjects"]) {
    await level(page, name).click();
    await expect(level(page, name)).toHaveAttribute("aria-pressed", "true");
  }
  await level(page, "Arcs").click();
  await said(page).getByRole("button", { name: "Taking apart and putting back" }).click();
  await expect(said(page).locator("ol > li").first()).toContainText("Direct products");
  await expect(page).toHaveURL(/idea=apart-together/);
  await level(page, "Atlas").click();
  await said(page).getByRole("button", { name: "What becomes small when this becomes large?" }).click();
  await still(page);
  expect(await crown(page, (c) => c.middle)).not.toBeNull();
  await page.keyboard.press("Escape");
  await still(page);
  expect(await crown(page, (c) => c.middle)).toBeNull();
});

test("the pages above the inquiries that are written are on the map", async ({ page }) => {
  await page.goto("/map");
  await still(page);
  await level(page, "Treatises").click();
  await expect(said(page).getByRole("link", { name: "What does a loop remember?" })).toHaveAttribute("href", "/treatise/loops");
  await said(page).getByRole("listitem").filter({ hasText: "Loops and coverings" }).getByRole("button", { name: "On the map" }).click();
  await expect(page).toHaveURL(/in=loops/);
  await expect(said(page).getByRole("link", { name: "Read: What does a loop remember?" })).toBeVisible();
  await level(page, "Arcs").click();
  await expect(said(page).locator('a[href="/arc/best"]')).toBeVisible();
  await level(page, "Atlas").click();
  await expect(said(page).locator('a[href="/atlas/lists"]')).toBeVisible();
  // A part of a subject is not called a treatise unless there is one to read.
  await page.goto("/map?in=groups");
  await expect(said(page).locator('a[href="/subject/groups"]')).toBeVisible();
  await expect(said(page).getByRole("heading", { name: "Its parts" })).toBeVisible();
});

test("on a sharp screen an inquiry answers where it stands, and leads to its readings and its neighbours", async ({ browser }) => {
  const context = await browser.newContext({ viewport: { width: 1280, height: 800 }, deviceScaleFactor: 2 });
  const page = await context.newPage();
  await page.goto("/map?in=fibres");
  await still(page);
  await expect(said(page).getByRole("link", { name: "Why do all the cosets of a subgroup have the same size?" })).toHaveAttribute("href", /^\/read\//);
  await expect(said(page).getByText("Goes on to")).toBeVisible();
  await said(page).getByRole("button", { name: "Close" }).click();
  await still(page);
  const at = await crown(page, (c) => c.anchors().find((a) => a.key === "fibres")!);
  await page.mouse.click(at.x, at.y);
  // Either a reading opens or the map updates its URL once it settles, as in still().
  await expect(page).toHaveURL(/in=fibres|\/read\//, { timeout: 15_000 });
  await context.close();
});

test("the way back from a reading leads to where it stands", async ({ page }) => {
  test.slow(); // Two map initialisations and a long reading.
  await page.goto("/map?in=fibres");
  const link = said(page).locator('a[href^="/read/"]').first();
  const href = (await link.getAttribute("href"))!;
  await link.click();
  await expect(page).toHaveURL(href, { timeout: 15_000 });
  await page.getByRole("link", { name: "Map", exact: true }).click();
  await expect(page).toHaveURL(/\/map\?/, { timeout: 15_000 });
  await still(page);
  await expect(said(page).getByRole("heading", { level: 2 })).toHaveText("Uniform fibres");
});

test("the arrow keys go from inquiry to inquiry", async ({ page }) => {
  await page.goto("/map");
  await still(page);
  await page.locator(".crown canvas").focus();
  await page.keyboard.press("ArrowRight");
  const title = said(page).getByRole("heading", { level: 2 });
  const first = await title.textContent();
  await page.keyboard.press("ArrowRight");
  await expect(title).not.toHaveText(first!);
});
