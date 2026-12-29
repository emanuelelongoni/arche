import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("the pins of a solid are counted by kinds", async ({ page }) => {
  await open(page, "/read/dev.grp.linear.pole-counting-equation.two-more");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("24 rotations and 26 poles. Two more.");
  await plate.getByRole("button", { name: "Pyramid over a square" }).click();
  await expect(plate).toContainText("4 rotations and 2 poles. Not two more.");
});

test("one product of quaternions gives the axis and the angle", async ({ page }) => {
  await open(page, "/read/dev.grp.linear.su2-covers-so3.half-the-angle");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("This turns by 120° about the axis (1, 1, 1).");
  await plate.getByRole("button", { name: "180°" }).first().click();
  await plate.getByRole("button", { name: "180°" }).last().click();
  await expect(plate).toContainText("The other sign, but the same rotation.");
});

test("five arrows give a shorter one again and again", async ({ page }) => {
  await open(page, "/read/dev.grp.reflections.crystal.five-arrows");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Nothing speaks against this order.");
  await plate.getByRole("button", { name: "Order 5" }).click();
  await expect(plate).toContainText("It has the length 0.618.");
  await plate.getByRole("button", { name: "Turn the thick arrow" }).click();
  await expect(plate).toContainText("It has the length 0.382.");
});

test("four moves carry the sheet three times as far as the marks", async ({ page }) => {
  await open(page, "/read/dev.grp.centres.two-centres.paper-on-the-table");
  const plate = page.locator(".plate").first();
  for (let i = 0; i < 4; i++) await plate.getByRole("button", { name: "Next move" }).click();
  await expect(plate).toContainText("It has moved by 3 times the distance of the marks.");
});

test("the kinds of centres of squared paper add up to two", async ({ page }) => {
  await open(page, "/read/dev.grp.centres.count.three-kinds");
  const plate = page.locator(".plate").first();
  for (const i of [1, 2, 3]) {
    await plate.getByRole("button", { name: `Centre number ${i}` }).focus();
    await page.keyboard.press("Enter");
  }
  await expect(plate).toContainText("= 2. These are all kinds.");
});

test("the tracks have no mirror, but a reflection with a step", async ({ page }) => {
  await open(page, "/read/dev.grp.crystal.seventeen.footprints");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("The line is a mirror.");
  await plate.getByRole("button", { name: "Tracks" }).click();
  await expect(plate).toContainText("do not cover the flags");
  await plate.getByRole("slider", { name: "Shift along the line" }).press("ArrowRight");
  await expect(plate).toContainText("Done twice, this is a shift by 1.");
});
