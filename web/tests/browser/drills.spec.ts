import { expect, test, type Locator, type Page } from "@playwright/test";

const READING = "/read/dev.grp.cosets.lagrange.equal-cosets";
const kept = (page: Page) => page.evaluate(() => JSON.parse(localStorage.getItem("arche-drills") ?? "null") as { piles: Record<string, string[]>; log: { drill: string; case?: string; result: string }[] } | null);
const pile = (page: Page, title: string) => page.locator(".pile", { hasText: title });
const button = (at: Locator, name: string) => at.getByRole("button", { name, exact: true });
/** Works through a pile with "Show me", or "Not sure" where that is asked. */
async function through(p: Locator) {
  for (let i = 0; i < 12; i++) {
    await button(p, "Show me").or(button(p, "Not sure")).click();
    await expect(p.locator(".drill__after, .check__answer")).toBeVisible();
    if (await button(p, "Next").isVisible()) await button(p, "Next").click();
    else return button(p, "Close").click();
  }
  throw new Error("The pile does not end.");
}

for (const width of [1280, 390])
  test(`every pile can be worked through, and nothing overflows (${width})`, async ({ page }) => {
    test.slow(); // Work through every exercise on this reading, then reload it.
    const errors: string[] = [];
    page.on("pageerror", (e) => errors.push(String(e)));
    await page.setViewportSize({ width, height: 900 });
    await page.goto(READING);
    const piles = page.locator(".pile");
    const n = await piles.count();
    expect(n).toBeGreaterThan(10);
    for (let i = 0; i < n; i++) await through(piles.nth(i));
    await expect(page.locator(".pile[data-shut]")).toHaveCount(n);
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(width);
    expect(await page.locator(".katex-error").count()).toBe(0);
    expect(errors).toEqual([]);
    const k = await kept(page);
    expect(k!.log.every((x) => x.drill && x.result === "helped")).toBe(true);
    expect(k!.log.some((x) => x.case)).toBe(true);
    // What was done is remembered.
    await page.reload();
    await expect(page.locator(".pile[data-shut]")).toHaveCount(n);
  });

test("a right answer, a wrong one, and the circles", async ({ page }) => {
  await page.goto(READING);
  const p = pile(page, "Cosets by hand");
  await expect(button(p, "Check")).toBeDisabled();
  await p.locator(".drill__opts button").nth(1).click();
  await p.locator(".drill__opts button").nth(5).click();
  await button(p, "Check").click();
  await expect(p.getByText("Right.")).toBeVisible();
  await button(p, "Next").click();
  await p.locator(".drill__opts button").nth(3).click();
  await button(p, "Check").click();
  await expect(p.getByText("Not yet.")).toBeVisible();
  await expect(p.getByText("Which of them contain")).toBeVisible();
  await expect(p.locator(".pile__dots [data-done=full]")).toHaveCount(1);
  await expect(p.locator(".pile__dots [data-done=half]")).toHaveCount(1);
});

test("an example made by the reader is tested", async ({ page }) => {
  await page.goto(READING);
  const p = pile(page, "Make one yourself");
  for (const x of ["1", "2"]) await button(p, x).click();
  await button(p, "Check").click();
  await expect(p.getByText("Right.")).toBeVisible();
  await button(p, "Next").click();
  for (const x of ["1", "2"]) await button(p, x).click();
  await button(p, "Check").click();
  await expect(p.getByText("This one tiles")).toBeVisible();
});

test("a yes or no opens its answer only when pressed", async ({ page }) => {
  await page.goto(READING);
  const q = page.locator(".pause", { hasText: "Could some other set do as well?" });
  await expect(q.getByText("It must.")).toHaveCount(0);
  await button(q, "Not sure").click();
  await expect(q.getByText("It must.")).toBeVisible();
  await expect(q.locator("[data-mark=right]")).toHaveText("Yes");
});

test("a guess written early is shown again later", async ({ page }) => {
  await page.goto(READING);
  await page.getByText("Write your guess").click();
  await page.locator("#guess .cm-content").fill("The sizes are harder");
  await expect(page.locator("#guess").getByText("Kept as you write.")).toBeVisible();
  await expect(page.locator(".recall")).toContainText("The sizes are harder");
});
