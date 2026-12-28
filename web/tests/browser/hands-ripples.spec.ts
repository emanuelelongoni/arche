import { expect, test } from "@playwright/test";
import { open } from "./plates";

const PAGE = "/read/dev.geo.ripples.flat-ring.paper-ring";

test("a wire with ripples: more of them come nearer, and the swing stays", async ({ page }) => {
  await open(page, PAGE);
  const plate = page.locator(".plate", { hasText: "A round wire gets" });
  await expect(plate).toContainText("24% of the radius");
  await expect(plate).toContainText("up to 87°");
  await plate.getByRole("button", { name: "many ripples" }).click();
  await expect(plate).toContainText("3.0% of the radius");
  await expect(plate).toContainText("up to 87°");
  await plate.getByRole("button", { name: "nothing to add" }).click();
  await expect(plate).toContainText("Nothing moves.");
  await plate.getByRole("slider", { name: "How many times as long" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("up to 25°");
});

test("the ring: ripples lengthen its lines, and it can be turned with the keys", async ({ page }) => {
  await open(page, PAGE);
  const plate = page.locator(".plate", { hasText: "A round tyre that is too small" });
  await expect(plate).toContainText("31% to 82%");
  await plate.getByRole("button", { name: "ripples upon ripples" }).click();
  await expect(plate).toContainText("89% to 93%");
  const ring = plate.getByRole("slider", { name: "Turn the ring" });
  await ring.focus();
  await page.keyboard.press("ArrowRight");
  await expect(ring).toHaveAttribute("aria-valuenow", "26");
});
