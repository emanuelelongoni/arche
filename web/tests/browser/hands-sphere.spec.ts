import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("the window on the globe: moved, resized, and blind to an order", async ({ page }) => {
  await open(page, "/read/dev.ana.sphere.one-factor.half-a-globe");
  const plate = page.locator(".plate").first();
  const centre = page.getByRole("slider", { name: "Centre of the window" });
  await expect(plate).toContainText("Average under the window: 0.1");
  await centre.focus();
  for (let i = 0; i < 6; i++) await page.keyboard.press("ArrowUp");
  await expect(centre).toHaveAttribute("aria-valuetext", "0° from the north pole");
  await expect(plate).toContainText("the pattern has the value 1.000");
  await plate.getByRole("button", { name: "63.4°" }).click();
  await expect(plate).toContainText("Average under the window: 0.000");
  await expect(plate).toContainText("no pattern of this order can be seen");
  await page.getByRole("slider", { name: "Order", exact: true }).focus();
  await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("The factor is 0.3");
  await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("No window misses order 1.");
});
