import { expect, test } from "@playwright/test";

test("by situation: from what one sees to the technique, and from there to a proof that uses it", async ({ page }) => {
  await page.goto("/techniques");
  await page.locator("#find .cues li", { hasText: "one that falls short could be improved" }).getByRole("link").click();
  await expect(page.locator("h1")).toHaveText("Choose an extremal object");
  await expect(page.getByRole("link", { name: "something is to be found" })).toHaveAttribute("href", "/techniques#find");
  // A link with words of its own inside a table is a link, and the table stays whole.
  await expect(page.locator("table a", { hasText: "A walk through every edge" })).toHaveAttribute("href", "/atom/comb.graphs.eulerian.proof");
  const work = page.locator("#at-work");
  expect(await work.locator("li").count()).toBeGreaterThan(20);
  expect(new Set(await work.locator(":scope > .rows .tag").allTextContents()).size).toBeGreaterThan(5);
});

test("a proof says what it does and where else that is done", async ({ page }) => {
  await page.goto("/atom/comb.graphs.eulerian");
  const aside = page.locator("details.route aside");
  await expect(aside.getByRole("link", { name: "Choose an extremal object" })).toBeVisible();
  await expect(aside).toContainText("a longest one is taken");
  await expect(aside).toContainText("The same in");
});

test("practice: a choice, then what the proofs do, and the next theorem", async ({ page }) => {
  await page.goto("/techniques/practice");
  const one = page.locator(".recognise");
  const first = await one.locator(".atom__title").textContent();
  await expect(one.getByRole("button")).toHaveCount(5);
  await one.getByRole("button").first().click();
  await expect(one.getByRole("status")).toBeFocused();
  await expect(one.locator('[data-used="true"] p').first()).toBeVisible();
  await expect(one.locator("[data-mine]")).toHaveCount(1);
  await one.getByRole("button", { name: "Next theorem" }).click();
  await expect(one.locator(".atom__title")).not.toHaveText(first!);
  await expect(one.getByRole("button")).toHaveCount(5);
});

test("a finished set leads to the next one, also at the next visit", async ({ page }) => {
  await page.goto("/techniques/practice");
  const title = page.locator(".recognise .atom__title");
  const seen = new Set<string>();
  for (let i = 0; i < 6; i++) {
    seen.add((await title.textContent())!);
    await page.getByRole("button", { name: "Something else, or nothing yet" }).click();
    await page.getByRole("button", { name: i < 5 ? "Next theorem" : "Six more" }).click();
  }
  await expect.poll(async () => seen.has((await title.textContent())!)).toBe(false);
  const seventh = await title.textContent();
  await page.reload();
  await expect(title).toHaveText(seventh!);
});

for (const at of ["/techniques", "/techniques/practice", "/atom/tech.telescope", "/atom/tech.more-things-than-places"])
  test(`${at}: nothing overflows on a phone, and every formula is set`, async ({ page }) => {
    await page.setViewportSize({ width: 390, height: 844 });
    await page.goto(at);
    await page.waitForLoadState("networkidle");
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(390);
    await expect(page.locator(".katex-error")).toHaveCount(0);
  });
