import { expect, test, type Locator, type Page } from "@playwright/test";
import { open } from "./plates";

const press = async (page: Page, at: Locator, key: string, n: number) => {
  await at.focus();
  for (let i = 0; i < n; i++) await page.keyboard.press(key);
};

test("a word is found among the digits, and the number is then in its interval", async ({ page }) => {
  await open(page, "/read/dev.top.orbits.one-orbit-everywhere.every-word-in-one-number");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("101 stands at the front after 6 steps.");
  await press(page, plate.getByRole("slider", { name: "The number of digits" }), "ArrowRight", 1);
  await expect(plate).toContainText("0101 stands at the front");
});

test("doubling separates two starts, and turning does not", async ({ page }) => {
  await open(page, "/read/dev.top.orbits.predict.fifty-five-steps");
  const plate = page.locator(".plate").first();
  await press(page, plate.getByRole("slider", { name: "The number of steps" }), "ArrowRight", 55);
  await expect(plate).toContainText("Before rounding they are about 0.2000 apart.");
  await plate.getByRole("button", { name: "doubling" }).or(plate.getByText("doubling", { exact: true })).first().click();
  await expect(plate).toContainText("At least a quarter apart for the first time after 18 steps.");
  await plate.getByRole("button", { name: "turning by √2" }).or(plate.getByText("turning by √2", { exact: true })).first().click();
  await expect(plate).toContainText("They stay as close as they were.");
});

test("return times that are fractions of each other come to an end", async ({ page }) => {
  await open(page, "/read/dev.top.orbits.flow.three-photographs");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("These sums give 4 different marks from 0 to 1.");
  await plate.getByRole("button", { name: "⁵⁄₃" }).or(plate.getByText("⁵⁄₃", { exact: true })).first().click();
  await expect(plate).toContainText("Larger numbers add no new marks. The marks are all multiples of ¹⁄₃ from 0 to 1.");
});

test("the means keep their product, and a fraction shows its tail", async ({ page }) => {
  await open(page, "/read/dev.top.orbits.watched-quantity.kept-and-falling");
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "Take a step" }).click();
  await expect(plate).toContainText("Their product is 5.");
  await open(page, "/read/dev.top.orbits.tail-and-cycle.one-by-fifty-six");
  await expect(page.locator(".plate").first()).toContainText("A tail of 2.");
});
