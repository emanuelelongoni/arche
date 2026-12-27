import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("the reader's own clock: an extra square root of one splits the number, and is put together from signs", async ({ page }) => {
  await open(page, "/read/dev.ring.cancel.square-roots.more-than-two");
  const plates = page.locator(".plate", { has: page.getByRole("slider", { name: "Hours of the clock" }) });
  await expect(plates).toHaveCount(2);
  await expect(plates.nth(0)).toContainText("So 21 divides 7 · 9 and neither of the two.");
  await plates.nth(0).getByRole("button", { name: "27 hours" }).click();
  await expect(plates.nth(0)).toContainText("2 of its hours have the square one.");
  await expect(plates.nth(1)).toContainText("27 has only one prime factor.");
});

test("a part of a clock has a one of its own, or none", async ({ page }) => {
  await open(page, "/read/dev.ring.cancel.corner.six-is-one");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "Hours of the clock" }) });
  await plate.getByRole("button", { name: "4", exact: true }).nth(1).click();
  await expect(plate).toContainText("4 leaves each of them as it is. It is their one, and it is not 1.");
  await plate.getByRole("button", { name: "2", exact: true }).first().click();
  await expect(plate).toContainText("None of them will do.");
});

test("a word in D and J is made shorter, and does the same", async ({ page }) => {
  await open(page, "/read/dev.ring.cancel.one-shift.the-lost-constant");
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "Take DJ away" }) });
  await plate.getByRole("button", { name: "Take DJ away" }).click();
  await expect(plate).toContainText("JD2");
  await expect(page.locator(".plate").first()).toContainText("Your word loses the rungs 1 and x.");
});

test("an arrow back ends the counting of paths", async ({ page }) => {
  await open(page, "/read/dev.ring.cancel.paths.a-sum-that-stops");
  const plates = page.locator(".plate", { has: page.getByRole("slider", { name: "Number of points" }) });
  await expect(plates.nth(0)).toContainText("From 1 to 4 there are 3 paths.");
  await plates.nth(0).getByRole("button", { name: "Arrow from 4 to 1" }).click();
  await expect(plates.nth(0)).toContainText("There is a round trip");
  await expect(plates.nth(1)).toContainText("1 − A has an inverse, and it does not count the paths.");
});

test("no product of angles obeys both laws", async ({ page }) => {
  await open(page, "/read/dev.ring.cancel.divisible.the-half-turn");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "The product w" }) });
  await expect(plate).toContainText("Neither law is content.");
  await plate.getByRole("slider", { name: "The product w" }).focus();
  for (let i = 0; i < 14; i++) await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("The first law is content. The second is not.");
});
