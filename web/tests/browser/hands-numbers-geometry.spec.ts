import { expect, test, type Locator } from "@playwright/test";
import { open } from "./plates";

const press = (at: Locator, name: string) => at.getByRole("button", { name, exact: true }).click();
const key = async (at: Locator, name: string, k: string) => {
  await at.getByRole("slider", { name, exact: true }).focus();
  await at.page().keyboard.press(k);
};

test("two numbers: pulled at the corner, met again in the books, and coins with their partners", async ({ page }) => {
  await open(page, "/read/dev.nt.division.linear-equation.reached-from-two");
  const [steps, books, coins] = [0, 1, 2].map((i) => page.locator(".plate").nth(i));
  await key(steps, "The corner of the rectangle", "ArrowRight");
  await expect(steps).toContainText("46 = 1 · 33 + 13");
  await expect(steps).toContainText("Reached: every integer.");
  await expect(books).toContainText("times 46");
  await press(books, "one is 0");
  await expect(books).toContainText("12 cannot be reached.");
  await coins.getByRole("button", { name: "13, cannot be paid" }).click();
  await expect(coins).toContainText("So the partner 17 − 13 = 4 can be paid, with 1 coin of 4.");
  await press(coins, "both even");
  await expect(coins).toContainText("there is no last one");
});

test("a sheet: its digits forwards and backwards, and the roots at a prime", async ({ page }) => {
  await open(page, "/read/dev.nt.digits.euclid.what-euclid-writes-down");
  const plates = page.locator(".plate");
  await press(plates.nth(0), "a screen, 16 by 9");
  await expect(plates.nth(0)).toContainText("[1; 1, 3, 2]");
  await expect(plates.nth(2)).toContainText("Both sheets are 16 long.");
  await open(page, "/read/dev.nt.padic.hensel.what-will-last");
  const start = page.locator(".plate").nth(1);
  await expect(start).toContainText("4 is more than 2 · 1. There is a root near 1.");
  await press(start, "x² = 5, start 1");
  await expect(start).toContainText("2 is not more than 2 · 1. The theorem says nothing.");
});
