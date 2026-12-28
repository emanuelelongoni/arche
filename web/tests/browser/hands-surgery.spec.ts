import { expect, test } from "@playwright/test";
import { open } from "./plates";

const READING = "/read/dev.top.surgery.no-procedure.the-suspects";

test("a walk spells a word, and a pulled corner changes it", async ({ page }) => {
  await open(page, READING);
  const plate = page.locator(".plate").first();
  await expect(plate.locator(".big")).toHaveText("Your walk spells aba−1b−1.");
  await plate.getByRole("button", { name: "a = 1" }).click();
  await expect(plate.locator(".big")).toHaveText("Your walk spells a.");
  await expect(plate).toContainText("needs no bridge");
  // The upper corner goes down, through the hole and out below it.
  await plate.getByRole("slider", { name: "Corner 2" }).focus();
  for (let i = 0; i < 9; i++) await page.keyboard.press("ArrowDown");
  await expect(plate.locator(".big")).toHaveText("Now the walk runs through a hole.");
  for (let i = 0; i < 8; i++) await page.keyboard.press("ArrowDown");
  await expect(plate.locator(".big")).toHaveText("Your walk crosses no thread.");
  await expect(plate).toContainText("As a law it says nothing");
});

test("a curve can be traded only if the others are strict enough", async ({ page }) => {
  await open(page, READING);
  const plate = page.locator(".plate", { has: page.getByRole("group", { name: "The four curves" }) });
  const curve = (i: number) => plate.locator(".stake").nth(i);
  await curve(0).click();
  await expect(plate.locator(".big")).toHaveText("The first curve cannot be spared.");
  await expect(curve(2)).toHaveText("1 = 1");
  for (const i of [2, 3, 0]) await curve(i).click();
  await expect(plate.locator(".big")).toHaveText("The first curve is traded.");
  await curve(1).click();
  await expect(plate.locator(".big")).toHaveText("Both tangled laws are gone.");
  await expect(plate).toContainText("at most sixteen");
  await plate.getByRole("button", { name: "Begin again" }).click();
  await expect(plate.locator(".big")).toHaveText("Press a curve to trade it.");
});
