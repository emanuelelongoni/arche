import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("two walkers in a tooth: the number of meetings grows with the height, their weight does not", async ({ page }) => {
  await open(page, "/read/dev.prob.walks.comb.last-meeting");
  const plate = page.locator(".plate", { has: page.locator(".crowd-line") });
  await expect(plate).toHaveCount(1);
  await expect(plate).toContainText("On average it is 10.3 times, with the weight 1.11.");
  const height = plate.getByRole("slider", { name: "Height of the first meeting" });
  await height.press("ArrowRight");
  await expect(plate).toContainText("followed for 121 steps");
  for (let i = 0; i < 9; i++) await height.press("ArrowRight");
  await expect(plate).toContainText("On average it is 20.6 times, with the weight 1.10.");
  const drawn = plate.locator(".crowd-line").first();
  const before = await drawn.getAttribute("d");
  await plate.getByRole("button", { name: "Other steps" }).click();
  await expect(drawn).not.toHaveAttribute("d", before!);
});
