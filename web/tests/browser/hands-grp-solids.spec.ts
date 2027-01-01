import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("two turns of a tetrahedron make four or twelve, never six", async ({ page }) => {
  await open(page, "/read/dev.grp.zoo.a4-tetrahedron.half-a-group");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("12 turns");
  await plate.getByRole("group", { name: "Second turn" }).getByRole("button", { name: "half 13" }).click();
  await expect(plate).toContainText("Numbers that you have met: 4, 12.");
});

test("a half turn hides from the painted faces and not from the diagonals", async ({ page }) => {
  await open(page, "/read/dev.grp.zoo.s4-cube.painted-faces");
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "Half turn, upright axis" }).click();
  await expect(plate).toContainText("But the cube has been turned.");
  await plate.getByRole("button", { name: "Watch the four diagonals" }).click();
  await expect(plate).toContainText(/\(1\s4\)\(2\s3\)/);
});

test("the classes of the tetrahedron leave room for four", async ({ page }) => {
  await open(page, "/read/dev.grp.zoo.a5-icosahedron.five-colours");
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "15 half turns" }).click();
  await expect(plate).toContainText("1 + 15 = 16. This does not divide 60.");
  await plate.getByRole("button", { name: "Tetrahedron" }).click();
  await plate.getByRole("button", { name: "3 half turns" }).click();
  await expect(plate).toContainText("So there may be a normal subgroup here.");
});

test("a matrix over three numbers and its negative", async ({ page }) => {
  await open(page, "/read/dev.grp.zoo.gl2-f3-acts-on-four-lines.one-of-two");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("has order 3");
  await plate.getByRole("button", { name: "Entry bottom left" }).click();
  await expect(plate).toContainText("not invertible");
  await plate.getByRole("button", { name: "Entry bottom left" }).click();
  await expect(plate).toContainText("The lines are permuted by");
});

test("three choices make a renaming, and as many committees stay as people", async ({ page }) => {
  await open(page, "/read/dev.grp.linear.points-and-hyperplanes.seven-committees");
  const plate = page.locator(".plate").first();
  for (const [x, y] of [[1, 1], [2, 2], [4, 5]]) {
    await plate.getByRole("button", { name: `Send ${x} to the place of ${y}` }).focus();
    await page.keyboard.press("Enter");
  }
  await expect(plate).toContainText("3 people stay, and 3 committees stay.");
});
