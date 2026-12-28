import { expect, test } from "@playwright/test";
import { open } from "./plates";

const READING = "/read/dev.comb.corridors.long.the-second-round";

test("the walk leads through ten doors to a second round trip, and back", async ({ page }) => {
  await open(page, READING);
  const plate = page.locator(".plate").first();
  await expect(plate.locator(".big")).toHaveText("This is the round trip that is given.");
  await expect(plate.getByRole("button", { name: "The door back" })).toHaveCount(0);
  await plate.getByRole("button", { name: "The door further on" }).click();
  await expect(plate.locator(".big")).toHaveText("You have gone through one door.");
  await plate.getByRole("button", { name: "The door further on" }).focus();
  await page.keyboard.press("Enter");
  await expect(plate.locator(".big")).toHaveText("You have gone through 2 doors.");
  await plate.getByRole("button", { name: "The door back" }).click();
  await expect(plate.locator(".big")).toHaveText("You have gone through one door.");
  await plate.getByRole("button", { name: "Walk to the end" }).click();
  await expect(plate.locator(".big")).toHaveText("This is a second round trip, after 10 doors.");
  await plate.getByRole("button", { name: "a cube" }).click();
  await plate.getByRole("button", { name: "Walk to the end" }).click();
  await expect(plate.locator(".big")).toHaveText("This is a second round trip, after 2 doors.");
});

test("in nets within nets the innermost piece is visited again and again", async ({ page }) => {
  await open(page, READING);
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "The room" }) });
  await expect(plate).toContainText("comes into the innermost piece 3 times");
  await plate.getByRole("button", { name: "28 towns" }).click();
  await expect(plate).toContainText("comes into the innermost piece 26 times");
  await plate.getByRole("slider").focus();
  await page.keyboard.press("ArrowRight");
  await expect(plate.locator(".big")).toHaveText("You have gone through one door.");
  await plate.getByRole("button", { name: "Walk to the end" }).click();
  await expect(plate.locator(".big")).toHaveText("This is a second round trip, after 275 doors.");
});
