import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("a triple is turned, and the family stays the same", async ({ page }) => {
  await open(page, "/read/dev.grp.actions.cauchy.rotating-tuples");
  const plate = page.locator(".plate", { has: page.locator(".triples") });
  await expect(plate.locator(".big")).toHaveText("(1 2 3), (1 2), (1 3)");
  for (let i = 0; i < 3; i++) await plate.getByRole("button", { name: "Turn it" }).click();
  await expect(plate.locator(".big")).toHaveText("(1 2 3), (1 2), (1 3)");
  await plate.getByRole("button", { name: "the turns of a square" }).click();
  await expect(plate).toContainText("16 is not a multiple of 3");
});

test("the reader's own map is the same in three parts, and says how it can be undone", async ({ page }) => {
  await open(page, "/read/dev.set.maps.composite.the-way-back");
  const plates = page.locator(".plate", { has: page.getByRole("slider", { name: "Size of the source" }) });
  await expect(plates).toHaveCount(3);
  await expect(plates.nth(1)).toContainText("Both b and c go to 3.");
  await plates.nth(0).getByRole("slider", { name: "Where c goes" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(plates.nth(0)).toContainText("Nowhere more than one: injective.");
  await expect(plates.nth(1)).toContainText("Yours can be undone afterwards, in 3 ways.");
  await expect(plates.nth(2)).toContainText("Name an element that goes to 2. There is none.");
});

test("the cross finds its right place, and the reader's own map goes on", async ({ page }) => {
  await open(page, "/read/dev.lin.svd.axes.cross-on-rubber");
  const plates = page.locator(".plate", { has: page.getByRole("slider", { name: "The image of (1, 0)" }) });
  await expect(plates.nth(0)).toContainText("90° before. Afterwards about");
  await plates.nth(0).getByRole("button", { name: "Turn the cross to the right place" }).click();
  await expect(plates.nth(0)).toContainText("A right angle before and after.");
  await expect(plates.nth(1)).toContainText("They are perpendicular");
  await plates.nth(0).getByRole("button", { name: "a quarter turn" }).click();
  await expect(plates.nth(0)).toContainText("Your map keeps every right angle.");
  await expect(plates.nth(2)).toContainText("There are no real eigenvalues.");
});
