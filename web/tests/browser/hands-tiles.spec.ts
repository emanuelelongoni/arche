import { expect, test } from "@playwright/test";
import { open } from "./plates";

const READING = "/read/dev.ana.fourier.tiles.cuts-that-move";

test("the reader draws a line, and sees its tiles and tops", async ({ page }) => {
  await open(page, READING);
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "The height of the cut at time 1" }) });
  await expect(plate.locator(".big")).toHaveText("10 tiles serve your line. 2 of them are tops, and the tops have the total length 1.");
  await expect(plate).toContainText("The line rests at 5 = 4 + 1.");
  await plate.getByRole("button", { name: "Restless" }).click();
  await expect(plate.locator(".big")).toHaveText("15 tiles serve your line. 6 of them are tops, and the tops have the total length 3.");
  await plate.getByRole("button", { name: "At the bottom" }).click();
  await expect(plate.locator(".big")).toHaveText("Nothing is kept, and no tile is needed.");
  await plate.getByRole("slider", { name: "The height of the cut at time 4" }).focus();
  await page.keyboard.press("ArrowUp");
  await expect(plate.locator(".big")).toContainText("1 tile serves your line. It is a top, and the top has the length");
});
