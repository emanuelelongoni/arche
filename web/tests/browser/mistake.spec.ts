import { expect, test, type Page } from "@playwright/test";

const log = (page: Page) => page.evaluate(() => JSON.parse(localStorage.getItem("arche-drills") ?? '{"log":[]}').log as { drill: string; result: string; by?: string }[]);
const READING = "dev.grp.foundations.generalised-associativity.any-bracketing";
const ORDERS = "dev.grp.foundations.order-divides-group-order.circles";
/** Goes through the exercises of the page until the one that is wanted, with "Show me". */
async function reach(page: Page, words: RegExp, reading = READING) {
  await page.goto(`/read/${reading}`);
  const here = page.locator(".pile .drill", { hasText: words }).first();
  for (let i = 0; i < 12 && !(await here.isVisible()); i++) {
    for (const pile of await page.locator(".pile").all()) {
      const skip = pile.getByRole("button", { name: /^(Show me|Not sure)$/ }).first();
      if ((await pile.locator(".drill", { hasText: words }).count()) || !(await skip.isVisible())) continue;
      await skip.click();
      const next = pile.getByRole("button", { name: "Next", exact: true });
      if (await next.isVisible()) await next.click();
    }
  }
  await expect(here).toBeVisible();
  return here;
}
const option = (d: ReturnType<Page["locator"]>, n: number) => d.locator(".drill__opts button").nth(n);

for (const width of [1280, 390])
  test(`a wrong answer that fits a mistake leads to a question about it, and then to the earlier idea (${width})`, async ({ page }) => {
    await page.setViewportSize({ width, height: 900 });
    const drill = await reach(page, /every group with exactly/, ORDERS);
    // Some element has order 12.
    await option(drill, 1).click();
    await drill.getByRole("button", { name: "Check", exact: true }).first().click();
    const box = drill.locator(".mistake");
    await expect(box).toContainText("fits a wrong rule");
    await box.getByRole("button", { name: "Ask me about just that" }).click();
    const asked = box.locator(".drill");
    await expect(asked).toHaveCount(1);
    // Is there a permutation of four points of order 6? Not to be sure counts as not known.
    await asked.getByRole("button", { name: "Not sure" }).click();
    await expect(box.getByRole("link")).toHaveAttribute("href", /^\/read\/dev\.grp\./);
    await expect(box.getByRole("link")).not.toHaveAttribute("href", `/read/${ORDERS}`);
    await box.getByRole("button", { name: "Another question about it" }).click();
    await expect(asked).toHaveCount(1);
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(width);
    expect(await box.locator(".katex-error").count()).toBe(0);
    const l = await log(page);
    expect(l.at(-1)!.by).toBe("next");
    expect(l.at(-1)!.drill).not.toContain(ORDERS);
  });

test("a right answer about the mistake closes it, and an answer that fits none opens nothing", async ({ page }) => {
  const drill = await reach(page, /whatever the group and the elements are/);
  await option(drill, 0).click();
  await drill.getByRole("button", { name: "Check", exact: true }).first().click();
  const box = drill.locator(".mistake");
  await box.getByRole("button", { name: "Ask me about just that" }).click();
  const { ask } = (await (await page.request.get("/mistake/power-to-each-factor")).json()) as { ask: { question: string; answer: number[]; options: string[]; id: string }[] };
  const shown = ask.find((q) => q.id.endsWith("/all-orders-divide-four"))!;
  for (const i of shown.answer) await box.locator(".drill__opts button").nth(i).click();
  await box.getByRole("button", { name: "Check", exact: true }).click();
  await expect(box).toContainText("This time you did not use that rule.");
  await expect(box.getByRole("link")).toHaveCount(0);
});

test("without a question that the reader can understand, the way back is shown at once", async ({ page }) => {
  // The first reading on groups: the other questions about this mistake speak of cosets and actions.
  const drill = await reach(page, /Where does .* send these elements/, "dev.grp.foundations.units-of-a-monoid.undo");
  for (const [i, n] of ["1", "3", "2"].entries()) await drill.locator("input").nth(i).fill(n);
  await drill.getByRole("button", { name: "Check", exact: true }).click();
  const box = drill.locator(".mistake");
  await expect(box).toContainText("acts first");
  await expect(box).toContainText("built up on this page");
  await expect(box.getByRole("button")).toHaveCount(0);
});
