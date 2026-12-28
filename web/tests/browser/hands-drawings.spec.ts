import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("a line lifted off the axis: infinitely many crossings at the height 0, finitely many everywhere else", async ({ page }) => {
  await open(page, "/read/dev.top.drawings.common-net.two-mapmakers");
  const plate = page.locator(".plate", { hasText: "Move the line up and down" });
  await expect(plate).toContainText("3 crossings.");
  await plate.getByRole("button", { name: "on the axis" }).click();
  await expect(plate).toContainText("Infinitely many crossings.");
  await page.getByRole("slider", { name: "The line" }).focus();
  await page.keyboard.press("ArrowUp");
  await expect(plate).toContainText("The line has moved up by about 10");
  await plate.getByRole("button", { name: "high above" }).click();
  await expect(plate).toContainText("One crossing.");
});
