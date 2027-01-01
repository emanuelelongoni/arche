import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("turning the cube goes through symmetries of the quaternions", async ({ page }) => {
  await open(page, "/read/dev.grp.zoo.q8-automorphisms.names-on-a-cube");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Round the corner stand i, j, k");
  await plate.getByRole("button", { name: "Turn on the table" }).click();
  await expect(plate).toContainText("i ↦ j, j ↦ −i, k ↦ k");
  await expect(plate).toContainText("Met so far: 2 of 24.");
});

test("a symmetry of the square's group moves six subgroups at most", async ({ page }) => {
  await open(page, "/read/dev.grp.homs.characteristic-in-normal.without-pointing");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("keeps all subgroups");
  await expect(plate).toContainText("The 4 dark ones are kept by every symmetry.");
});

test("the row of the square has equal numbers and is not complete", async ({ page }) => {
  await open(page, "/read/dev.grp.self.centreless.when-the-tower-stops");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Not all come from inside.");
  await plate.getByRole("button", { name: "Group number 2, 20 elements" }).click();
  await expect(plate).toContainText("The group is complete.");
  await plate.getByRole("button", { name: "Square" }).click();
  await expect(plate).toContainText("different elements give the same conjugation");
});
