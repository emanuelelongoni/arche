import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("points are chosen in the cosets, and the errors follow", async ({ page }) => {
  await open(page, "/read/dev.grp.sections.cocycle.square-roots");
  const table = page.locator(".plate", { has: page.locator(".points__table") });
  await expect(table.locator(".big")).toHaveText("1 error in the table.");
  await table.getByRole("button", { name: "Choose 5", exact: true }).click();
  await expect(table.locator(".big")).toHaveText("No error: the choice respects products.");
  await table.getByRole("button", { name: "{0, 2} in the clock with 4 hours" }).click();
  await expect(table).toContainText("Each of them has errors.");
});

test("a subgroup of pairs grows, and its cosets are put beside each other", async ({ page }) => {
  await open(page, "/read/dev.grp.products.goursat.matching-quotients");
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "Put the cosets beside each other" }) });
  await expect(plate).toContainText("3 cosets are matched with 3");
  await plate.getByRole("button", { name: "Put the cosets beside each other" }).click();
  await expect(plate.locator(".ctable > i").nth(2)).toHaveText("3");
  await plate.getByRole("button", { name: "C₄ × C₄" }).click();
  await expect(plate.locator(".big")).toHaveText("Each entry determines the other one.");
  await plate.getByRole("button", { name: "(1, 0)", exact: true }).click();
  await expect(plate.locator(".big")).toHaveText("L is a product: the entries are independent.");
});

test("a reflection is corrected until it generates a quaternion group", async ({ page }) => {
  await open(page, "/read/dev.grp.products.d4-c4-is-q8-c4.a-shared-centre");
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "t is sc", exact: true }) });
  await expect(plate.locator(".big")).toHaveText("These two generate the symmetries of a square.");
  await plate.getByRole("button", { name: "t is sc", exact: true }).click();
  await expect(plate.locator(".big")).toHaveText("These two generate a quaternion group.");
});

test("the numbers of a semidirect product are scrubbed, and only possible twists are offered", async ({ page }) => {
  await open(page, "/read/dev.grp.products.semidirect.same-twist");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "How many values x has" }) });
  await expect(plate.locator(".big")).toHaveText("With t = 3: 5 elements of order two.");
  await plate.getByRole("slider", { name: "How many values x has" }).focus();
  await page.keyboard.press("ArrowLeft");
  await plate.getByRole("slider", { name: "How many values j has" }).focus();
  await page.keyboard.press("ArrowRight");
  await plate.getByRole("button", { name: "t = 2" }).click();
  await expect(plate).toContainText("4 has the same powers and gives an isomorphic group.");
});
