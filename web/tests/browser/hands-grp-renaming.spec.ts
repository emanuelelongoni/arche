import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("a formula is drawn, and the divisors that have been met are marked", async ({ page }) => {
  await open(page, "/read/dev.grp.renaming.values.three-values");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("15 values");
  await plate.getByRole("button", { name: "All round" }).click();
  await expect(plate).toContainText("12 values. 10 of the 120");
  await plate.getByRole("button", { name: "Four unknowns" }).click();
  await expect(plate).toContainText("3 values. 8 of the 24");
  await plate.getByRole("button", { name: "One arrow" }).click();
  await expect(plate).toContainText("20 values");
  await plate.getByRole("button", { name: "Unknown 1" }).focus();
  await page.keyboard.press("Enter");
  await plate.getByRole("button", { name: "Unknown 2" }).focus();
  await page.keyboard.press("Enter");
  await expect(plate).toContainText("1 value. 120 of the 120");
});

test("the hotel leaves one exchange, and two after a longer step", async ({ page }) => {
  await open(page, "/read/dev.grp.renaming.no-sign.endless-hotel");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("one pair has changed places");
  await plate.getByRole("button", { name: "Two steps" }).click();
  await expect(plate).toContainText("two pairs have changed places");
  await plate.getByRole("button", { name: "Only three pairs" }).click();
  await plate.getByRole("checkbox", { name: "Rooms 0 and 1" }).click();
  await expect(plate).toContainText("This is an even number.");
});

test("two shuffles, their notes, and the note of the product", async ({ page }) => {
  await open(page, "/read/dev.grp.permutations.normal-subgroups-of-sn.two-notes");
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: /^e, all days stay/ }).click();
  await plate.getByRole("button", { name: /^\(1 2\)\(3 4\), all days stay/ }).click();
  await expect(plate).toContainText("Together it is (1 2)(3 4): all days stay.");
});
