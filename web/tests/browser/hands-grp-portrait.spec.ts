import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("the octagon carries the mirrors of the square to one another", async ({ page }) => {
  await open(page, "/read/dev.grp.zoo.d4-automorphisms.corners-and-sides");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("a to b, b to c, c to d, d to a");
  await plate.getByRole("slider", { name: "Eighths of a turn" }).press("ArrowRight");
  await expect(plate).toContainText("a to c, b to d, c to a, d to b");
  await expect(plate).toContainText("Diagonals stay diagonals.");
});

test("name tags are exchanged, and the list is written again", async ({ page }) => {
  await open(page, "/read/dev.grp.portrait.visible-automorphisms.new-names");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Only 4 of the 8 motions");
  await plate.getByRole("button", { name: "Place 1, name 1" }).click();
  await plate.getByRole("button", { name: "Place 2, name 0" }).click();
  await expect(plate).toContainText("All 8 motions were on the old list.");
});

test("minus one leaves the cosets alone, and the telephone allows two squares", async ({ page }) => {
  await open(page, "/read/dev.grp.portrait.quaternion-four-dimensions.follow-minus-one");
  let plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "−1", exact: true }).click();
  await expect(plate).toContainText("−1 cannot be told from 1");
  await open(page, "/read/dev.grp.portrait.reversed-half.one-question");
  plate = page.locator(".plate").first();
  await expect(plate).toContainText("this cannot be");
  const t = plate.getByRole("slider", { name: "Exponent of b squared" });
  await t.press("ArrowRight");
  await t.press("ArrowRight");
  await expect(plate).toContainText("the group has 12 elements");
});
