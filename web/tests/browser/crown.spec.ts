import { readdirSync } from "node:fs";
import path from "node:path";
import { expect, test, type Page } from "@playwright/test";

/** The plan has one file for each subject. */
const SUBJECTS = readdirSync(path.resolve("../docs/proposals/levels/units")).filter((f) => f.endsWith(".yaml")).length;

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
    expect(names).toHaveLength(SUBJECTS);
    // The scale of levels fits, so that all of them can be reached.
    const bar = page.getByRole("navigation", { name: "How near" });
    expect(await bar.evaluate((n) => n.scrollWidth - n.clientWidth)).toBeLessThanOrEqual(1);
    await page.close();
  }
});

test("each level is one press away", async ({ page }) => {
  await page.goto("/map");
  for (const name of ["Treatises", "Inquiries", "Readings", "Subjects"]) {
    await level(page, name).click();
    await expect(level(page, name)).toHaveAttribute("aria-pressed", "true");
  }
  await level(page, "Ideas").click();
  await said(page).getByRole("button", { name: "Taking apart and putting back" }).click();
  await expect(said(page).locator("ol > li").first()).toContainText("Direct products");
  await expect(page).toHaveURL(/idea=apart-together/);
  await level(page, "Questions").click();
  await said(page).getByRole("button", { name: "What becomes small when this becomes large?" }).click();
  await still(page);
  expect(await crown(page, (c) => c.middle)).not.toBeNull();
  await page.keyboard.press("Escape");
  await still(page);
  expect(await crown(page, (c) => c.middle)).toBeNull();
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
  // Either the leaf under the pointer opened, or the inquiry was chosen.
  await expect(page).toHaveURL(/in=fibres|\/read\//);
  await context.close();
});

test("the way back from a reading leads to where it stands", async ({ page }) => {
  await page.goto("/map?in=fibres");
  const link = said(page).locator('a[href^="/read/"]').first();
  const href = (await link.getAttribute("href"))!;
  await link.click();
  await expect(page).toHaveURL(new RegExp(href.replaceAll(".", "\\.")));
  await page.getByRole("link", { name: "Map", exact: true }).click();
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
