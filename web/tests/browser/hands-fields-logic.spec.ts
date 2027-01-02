import { expect, test } from "@playwright/test";
import { open } from "./plates";

const F = "/read/dev.fld.";

test("a number of the reader goes from the powers into the matrix", async ({ page }) => {
  await open(page, `${F}extensions.algebraic-elements.sum-of-two-roots`);
  const [powers, matrix] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await powers.getByRole("button", { name: "√2 + √3", exact: true }).click();
  await expect(powers.locator(".duo__say")).toContainText("X4 − 10X² + 1");
  await expect(matrix.locator(".duo__say")).toContainText("X4 − 10X² + 1");
  const first = matrix.getByRole("slider").first();
  await first.focus();
  await page.keyboard.press("ArrowRight");
  await expect(powers.getByRole("slider").first()).toHaveText("1");
});

test("a renaming of the roots is met again in the field, and an equation notices it", async ({ page }) => {
  await open(page, `${F}symmetry.relations.which-permutations`);
  const [notice, field] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await expect(notice.locator(".big")).toHaveText("Both sums notice.");
  await notice.getByRole("button", { name: "a quarter turn", exact: true }).click();
  await expect(field.locator(".big")).toHaveText("Yours belongs to one automorphism.");
  await field.getByRole("button", { name: "exchange c and ic", exact: true }).click();
  await expect(notice.locator(".big")).toHaveText("Both sums notice.");
});

test("the roots are the same in every field, and the primes differ", async ({ page }) => {
  await open(page, `${F}embeddings.perfect.roots-coincide`);
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "X4 + X² + 1", exact: true }).click();
  await plate.getByRole("button", { name: "modulo 2", exact: true }).click();
  await expect(plate).toContainText("The derivative is 0");
});

test("√3 and √6 together forbid what neither forbids alone", async ({ page }) => {
  await open(page, `${F}symmetry.larger-base.what-is-left`);
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "√3", exact: true }).click();
  await expect(plate.locator(".big")).toHaveText("All eight are left.");
  await plate.getByRole("button", { name: "√6", exact: true }).click();
  await expect(plate.locator(".big")).toHaveText("Four of eight are left.");
});
