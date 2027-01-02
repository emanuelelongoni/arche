import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("the plane is pressed onto a line for a square, and not for 2", async ({ page }) => {
  await open(page, "/read/dev.fld.extensions.finite-domain.room-to-divide");
  const d = page.getByRole("slider", { name: "The square of s" });
  const plate = page.locator(".plate", { has: d });
  await expect(plate).toContainText("Nothing is lost.");
  await expect(plate).toContainText("Not pressed yet");
  await d.focus();
  await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("Pressed onto a line.");
  await page.getByRole("slider", { name: "The number a" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("with 3 times its area");
  await d.focus();
  for (let i = 0; i < 3; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("Every multiple of 2 + s lies on the dark line");
  await expect(plate).toContainText("Pressed so far with s² = 1, 4");
});
