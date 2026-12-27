import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("the cars on the ring: six fit exactly, seven never", async ({ page }) => {
  await open(page, "/read/dev.geo.eight.bound.counted-twice");
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "7 cars" }) });
  await expect(plate).toContainText("the count leaves room for 5 cars");
  await plate.getByRole("slider", { name: "Car 2" }).focus();
  await page.keyboard.press("ArrowLeft");
  await page.keyboard.press("ArrowLeft");
  await expect(plate.locator(".big")).toHaveText("Pair by pair: 5 + 0 = 5.");
  await plate.getByRole("button", { name: "6 cars" }).click();
  await expect(plate).toContainText("no wave but the constant one has anything left");
  await plate.getByRole("button", { name: "7 cars" }).click();
  await expect(plate).toContainText("some cars overlap wherever you put them");
});

test("the grid: nothing is lost at the spacing 1, and a closer one is no packing", async ({ page }) => {
  await open(page, "/read/dev.geo.eight.perfect.nothing-lost");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "The spacing of the grid" }) });
  await expect(plate.locator(".big")).toHaveText("1 = 1 > 0.71");
  await plate.getByRole("slider").focus();
  for (let i = 0; i < 8; i++) await page.keyboard.press("ArrowLeft");
  await expect(plate.locator(".big")).toHaveText("1 = 1 = 1");
  await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("Such a grid is no packing");
});

test("the four paths change places", async ({ page }) => {
  await open(page, "/read/dev.geo.eight.paths.four-ways-to-i");
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "from i upwards" }) });
  await expect(plate).toContainText("Then it is the path from 1 to i.");
  await plate.getByRole("button", { name: "from i upwards" }).click();
  await expect(plate).toContainText("The image lies on the path from 0 to i.");
  await plate.getByRole("slider", { name: "The point z" }).focus();
  for (let i = 0; i < 20; i++) await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("The point i stays where it is.");
});

test("only one constant keeps the transform from being negative", async ({ page }) => {
  await open(page, "/read/dev.geo.eight.sign.it-only-falls");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "The constant c" }) });
  await expect(plate.locator(".big")).toHaveText("The transform is negative just above |x|² = 2.");
  await plate.getByRole("button", { name: "Take 36/π²" }).click();
  await expect(plate.locator(".big")).toHaveText("The transform is nowhere negative.");
  await plate.getByRole("slider").focus();
  await page.keyboard.press("ArrowRight");
  await page.keyboard.press("ArrowRight");
  await expect(plate.locator(".big")).toHaveText("The transform is negative just below |x|² = 2.");
});
