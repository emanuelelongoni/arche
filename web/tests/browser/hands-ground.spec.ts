import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const plate = (page: Page, holds: string) => page.locator(".plate").filter({ hasText: holds }).first();
const press = async (page: Page, key: string, times: number) => {
  for (let i = 0; i < times; i++) await page.keyboard.press(key);
};

test("a walk with the angle of 3 + 4i is nearly home after 61 steps", async ({ page }) => {
  await open(page, "/read/dev.set.complex.roots.five-steps-home");
  const walk = plate(page, "a part of a whole turn");
  await walk.getByRole("button", { name: "the angle of 3 + 4i" }).click();
  const on = walk.getByRole("button", { name: "On until home is nearer than ever" });
  await on.click();
  await on.click();
  await expect(walk).toContainText("Is this home?");
});

test("two tubes opposite each other balance", async ({ page }) => {
  await open(page, "/read/dev.set.complex.roots.five-steps-home");
  const ring = plate(page, "10 places");
  await ring.getByRole("button", { name: "10 places" }).click();
  const full = ring.locator('[role=checkbox][aria-checked="true"]');
  while (await full.count()) await full.first().press("Enter");
  for (const n of [3, 8]) await ring.getByRole("checkbox", { name: `Place ${n}`, exact: true }).press("Enter");
  await expect(ring).toContainText("Balanced, with 2 tubes.");
});

test("the letter fits into the outline when its two arrows do", async ({ page }) => {
  await open(page, "/read/dev.lin.plane.tables.letter-on-rubber");
  const sheet = plate(page, "a hard one");
  await expect(sheet).toContainText("It does not fit yet.");
  // turned: (1, 0) goes to (0, 1) and (0, 1) goes to (-1, 0)
  await sheet.getByRole("slider", { name: "Where (1, 0) goes" }).focus();
  await press(page, "ArrowLeft", 2);
  await press(page, "ArrowUp", 2);
  await sheet.getByRole("slider", { name: "Where (0, 1) goes" }).focus();
  await press(page, "ArrowLeft", 2);
  await press(page, "ArrowDown", 2);
  await expect(sheet).not.toContainText("It does not fit yet.");
});

test("a basket at a right angle to the prices costs nothing", async ({ page }) => {
  await open(page, "/read/dev.lin.plane.scalar.shopping-list");
  const shop = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "The prices p" }) });
  const q = shop.getByRole("slider", { name: "The basket q" });
  const [x, y] = (await q.getAttribute("aria-valuetext"))!.split(", ").map(Number);
  await q.focus();
  await press(page, x > -2 ? "ArrowLeft" : "ArrowRight", Math.abs(x + 2));
  await press(page, y > 3 ? "ArrowDown" : "ArrowUp", Math.abs(y - 3));
  await expect(shop).toContainText("= 0");
});

test("the strips multiply", async ({ page }) => {
  await open(page, "/read/dev.ana.exp.logarithm.two-strips");
  const strips = plate(page, "Push the upper strip");
  await strips.getByRole("slider", { name: "The upper strip", exact: true }).focus();
  await press(page, "ArrowRight", 5);
  await expect(strips).toContainText("2.5 · 3 = 7.5");
});

test("imaginary interest turns the coin, and more payments keep it on the circle", async ({ page }) => {
  await open(page, "/read/dev.ana.exp.euler.imaginary-interest");
  const bank = plate(page, "the bank pays");
  await bank.getByRole("slider", { name: "How many payments" }).focus();
  await press(page, "ArrowRight", 20);
  await expect(bank).toContainText("1000");
  await expect(bank).toContainText("Length 1.0");
});
