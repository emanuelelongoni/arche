import { expect, test, type Locator } from "@playwright/test";
import { open } from "./plates";

const press = (at: Locator, name: string) => at.getByRole("button", { name, exact: true }).click();
const key = async (at: Locator, name: string, k: string) => {
  await at.getByRole("slider", { name, exact: true }).focus();
  await at.page().keyboard.press(k);
};

test("two numbers of one's own: the row of amounts turned round, the last square, and all the ways to a number", async ({ page }) => {
  await open(page, "/read/dev.nt.division.linear-equation.reached-from-two");
  const [coins, steps, books] = [0, 1, 2].map((i) => page.locator(".plate").nth(i));
  await expect(coins).toContainText("From 0 to 17 there are 18 amounts, and 9 of them are pale.");
  await press(coins, "Lay the same row below it, turned round");
  await expect(coins.getByRole("img")).toHaveAttribute("aria-label", /17 pale over 0 dark$/);
  await press(coins, "both even");
  await expect(coins).toContainText("There is no last pale amount.");
  await press(coins, "a coin of 1");
  await expect(coins).toContainText("Every amount can be paid.");
  await expect(steps).not.toContainText("there is room for");
  await press(steps, "Count the last squares along both sides");
  await expect(steps).toContainText("there is room for exactly 15 and 11 of them.");
  await key(steps, "The corner of the rectangle", "ArrowRight");
  await expect(steps).toContainText("46 = 1 · 33 + 13");
  await expect(steps).toContainText("Reached: every integer.");
  await expect(books).toContainText("times 46");
  await press(books, "45 and 33");
  await expect(books).toContainText("78 = 78 · 45 − 104 · 33.");
  for (let i = 0; i < 7; i++) await key(books, "How often the way back is added", "ArrowRight");
  await expect(books).toContainText("78 = 1 · 45 + 1 · 33.");
  await expect(books).toContainText("no change is needed");
  await press(books, "one is 0");
  await expect(books).toContainText("78 cannot be reached.");
});
