import { expect, test } from "@playwright/test";

const answers = (page: import("@playwright/test").Page) => page.locator(".search__list > li > a");

test("finds while one types, with mathematics in the names, and the address keeps the words", async ({ page }) => {
  await page.goto("/find");
  await page.getByRole("searchbox").fill("lagranges theor");
  await expect(answers(page).first()).toHaveAttribute("href", "/atom/grp.cosets.lagrange");
  await expect(answers(page).first()).toContainText("Statement · ");
  await expect(page).toHaveURL(/\/find\?q=lagranges\+theor$/);
  await page.getByRole("searchbox").fill("x^2+y^2=z^2");
  await expect(answers(page).first()).toContainText("Pythagorean");
  await expect(page.locator(".search__list .katex").first()).toBeVisible();
  await page.getByRole("button", { name: "Exercises" }).click();
  await expect(answers(page).first()).toContainText("Problem");
  await expect(page).toHaveURL(/kind=exercises/);
  await page.reload();
  await expect(page.getByRole("searchbox")).toHaveValue("x^2+y^2=z^2");
  await expect(answers(page).first()).toContainText("Problem");
});

test("arrows go through the answers, typing goes on, and Enter opens the first, also before it is there", async ({ page }) => {
  await page.goto("/find?q=cosets");
  await expect(answers(page).nth(2)).toBeVisible();
  const box = page.getByRole("searchbox");
  await box.press("ArrowDown");
  await expect(answers(page).first()).toBeFocused();
  await page.keyboard.press("ArrowDown");
  await expect(answers(page).nth(1)).toBeFocused();
  await page.keyboard.press("ArrowUp");
  await page.keyboard.press("ArrowUp");
  await expect(box).toBeFocused();
  await page.keyboard.press("ArrowDown");
  await page.keyboard.press("s");
  await expect(box).toBeFocused();
  // Several pages are named after Yoneda's lemma, and which of them stands first changes with the library.
  const { places } = await (await page.request.get("/api/find?q=yoneda+lemma+core")).json();
  expect(places[0].title).toMatch(/Yoneda(.s)? lemma/);
  await box.fill("yoneda lemma core");
  await box.press("Enter");
  await expect(page).toHaveURL((url) => url.pathname === places[0].href);
});

test("says what it took a word for, what is not there, and never runs what somebody types", async ({ page }) => {
  await page.goto("/find?q=eigenvlaue");
  await expect(page.getByRole("status")).toContainText("does not know “eigenvlaue”");
  await expect(answers(page).first()).toContainText(/eigenvalue/i);
  await page.getByRole("searchbox").fill("zzzzqqq");
  await expect(page.getByRole("status")).toContainText("Nothing in the library answers");
  await expect(answers(page)).toHaveCount(0);
  await page.getByRole("searchbox").fill('<img src=x onerror="window.ran=1"> group');
  await expect(answers(page).first()).toBeVisible();
  expect(await page.evaluate(() => "ran" in window)).toBe(false);
  expect(await page.locator(".search img").count()).toBe(0);
});
