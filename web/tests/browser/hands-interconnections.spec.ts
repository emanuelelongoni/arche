import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("the reader's own rule has a trail, and the same rule goes on with fractions", async ({ page }) => {
  await open(page, "/read/dev.lin.dimension.chains.the-trail");
  const plates = page.locator(".plate");
  await expect(plates.nth(0)).toContainText("(1, 0) is missed, and its trail never ends.");
  await expect(plates.nth(1)).toContainText("f(f(y)) − 2 y = 0");
  await plates.nth(0).getByRole("slider", { name: "The point" }).focus();
  await page.keyboard.press("ArrowUp");
  await expect(plates.nth(0)).toContainText("It lies on the trail of (1, 0)");
  await expect(plates.nth(1)).toContainText("was not missed at all");
  await plates.nth(0).getByRole("button", { name: "a shear" }).click();
  await expect(plates.nth(0)).toContainText("Nothing is missed");
  await plates.nth(0).getByRole("button", { name: "the sum, twice" }).click();
  await expect(plates.nth(0)).toContainText("the theorem says nothing about it");
  await expect(plates.nth(1)).toContainText("nothing to divide by");
});

test("an unfair answer is averaged, and equal shares are looked for on a clock", async ({ page }) => {
  await open(page, "/read/dev.geo.affine.average.ask-everybody");
  const [loaf, clock] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await expect(loaf).toContainText("6 different images");
  await expect(loaf.getByRole("group", { name: /All ways to share/ }).getByRole("slider", { name: "Your answer" })).toHaveAttribute("aria-valuemax", "16");
  await loaf.getByRole("button", { name: "x and y exchanged" }).click();
  await expect(loaf).toContainText("every other point of the broken line");
  await clock.getByRole("slider", { name: "The share of each person" }).focus();
  for (let i = 0; i < 2; i++) await page.keyboard.press("ArrowRight");
  await expect(clock).toContainText("No other share does it.");
  await clock.getByRole("slider", { name: "Number of people" }).focus();
  await page.keyboard.press("ArrowLeft");
  await expect(clock).toContainText("always add up to 0, 4 or 8");
});

test("one figure is carried to another, and heights do not arrive as heights", async ({ page }) => {
  await open(page, "/read/dev.geo.motions.invariants.rubber-sheet");
  const [carry, one] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];  await expect(carry).toContainText("multiply by about 1.34");
  await carry.getByRole("button", { name: "three on a line" }).click();
  await expect(carry).toContainText("A map that keeps shapes does it");
  await carry.getByRole("slider", { name: "R′ on the line" }).focus();
  await page.keyboard.press("ArrowRight");  await expect(carry).toContainText("None of them does it");
  await page.keyboard.press("ArrowRight");
  const held = carry.getByRole("slider", { name: "R′ on the line" });
  await expect(held).toHaveAttribute("aria-valuetext", "t = 1");
  // Where R′ lies on Q′, each of the two can still be taken in hand.
  const [q, r] = [await carry.getByRole("slider", { name: "Q′" }).locator(".dot-b").boundingBox(), await held.locator(".hit").boundingBox()];
  expect(Math.hypot(q!.x + q!.width / 2 - r!.x - r!.width / 2, q!.y + q!.height / 2 - r!.y - r!.height / 2)).toBeGreaterThan(r!.width / 2 + q!.width / 2);
  await expect(one).toContainText("None of the heights arrives as a height.");
  await one.getByRole("button", { name: "two equal sides" }).click();
  await expect(one).toContainText("Only the height from C arrives as a height.");
  await one.getByRole("button", { name: "the medians" }).click();
  await expect(one).toContainText("whatever your triangle is");
});
