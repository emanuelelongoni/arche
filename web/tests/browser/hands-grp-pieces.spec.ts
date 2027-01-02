import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("the divisor diagram counts from where one stands", async ({ page }) => {
  await open(page, "/read/dev.grp.series.counting-composition-series.ways-down");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("From 60 there are 12 ways down to 1.");
  await plate.getByRole("button", { name: "12: 3 ways down" }).click();
  await expect(plate).toContainText("From 12 there are 3 ways down to 1.");
});

test("the quarter turn keeps the line of (2, 1) modulo 5", async ({ page }) => {
  await open(page, "/read/dev.grp.series.operator-jordan-holder-equivalence.kept-by-the-turn");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("The line is not kept.");
  await plate.getByRole("slider", { name: "Number of the line" }).press("ArrowRight");
  await expect(plate).toContainText("The line is kept, and on it the turn multiplies by 2.");
});

test("two routes through the whole numbers share the refined pieces", async ({ page }) => {
  await open(page, "/read/dev.grp.series.schreier-refinement.four-and-six");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("with the pieces 2, 2, 3, ℤ");
  await plate.getByRole("slider", { name: "First number" }).press("ArrowRight");
  await expect(plate).toContainText("ℤ > 5ℤ > 30ℤ > 0");
});
