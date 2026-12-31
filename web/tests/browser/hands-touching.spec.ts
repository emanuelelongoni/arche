import { expect, test } from "@playwright/test";
import { open } from "./plates";

const AT = "/read/dev.geo.packing.touching.a-thirteenth-ball";

test("the reader's twelve balls are rolled, and met again with their scores", async ({ page }) => {
  await open(page, AT);
  const far = page.getByRole("slider", { name: "How far the balls have moved" });
  await far.focus();
  for (let i = 0; i < 21; i++) await page.keyboard.press("ArrowRight");
  await expect(far).toHaveText("84 of 100");
  const plates = page.locator(".plate", { has: page.locator(".balls") });
  await expect(plates.nth(0)).toContainText("The smallest angle is 63.4°.");
  await expect(plates.nth(0)).toContainText("No outer ball touches another one.");
  await expect(plates.nth(2)).toContainText("from the rest: 1260.");
});

test("a ball is pulled, all are pushed apart, and thirteen still overlap", async ({ page }) => {
  await open(page, AT);
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "Push them apart" }) });
  const before = await plate.locator(".big").textContent();
  const ball = plate.locator(".ball__grab").last();
  await ball.scrollIntoViewIfNeeded();
  const b = (await ball.boundingBox())!;
  await page.mouse.move(b.x + b.width / 2, b.y + b.height / 2);
  await page.mouse.down();
  await page.mouse.move(b.x + b.width / 2 + 60, b.y + b.height / 2 + 20, { steps: 6 });
  await page.mouse.up();
  await expect(plate.locator(".big")).not.toHaveText(before!);
  await plate.getByRole("button", { name: "Begin again" }).click();
  await plate.getByRole("button", { name: "Push them apart" }).click();
  await expect(plate.locator(".big")).toContainText("57.1°");
  await page.getByRole("button", { name: "your thirteen" }).click();
  await expect(page.locator(".plate", { has: page.locator(".scores") })).toContainText("17745");
});
