import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("elimination without division, and a system in whole numbers", async ({ page }) => {
  await open(page, "/read/dev.mod.grid.diagonal.six-ten-fifteen");
  const moves = page.locator(".plate");
  await moves.getByRole("button", { name: "2, 2", exact: true }).click();
  await expect(moves).toContainText("Done. This is the diagonal form");
  await moves.getByRole("button", { name: "2, 3", exact: true }).click();
  await moves.getByRole("button", { name: "row 2", exact: true }).click();
  await moves.getByRole("group", { name: "row 1", exact: true }).getByRole("button", { name: "add" }).click();
  await expect(moves).toContainText("1 step so far.");
  await expect(moves).toContainText("That of the 2 × 2 minors is 6.");
  await open(page, "/read/dev.mod.grid.solve.a-hidden-half");
  const [reach, moduli] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await expect(reach).toContainText("A certificate");
  await expect(moduli).toContainText("There is none modulo 4, 8 and 12.");
  await reach.getByRole("slider", { name: "The right side" }).focus();
  for (let i = 0; i < 2; i++) await page.keyboard.press("ArrowUp");
  await expect(reach).toContainText("A whole solution");
  await expect(moduli).toContainText("one modulo every number");
});

test("a basis row by row, and fitting axes", async ({ page }) => {
  await open(page, "/read/dev.mod.grid.bases.four-and-six");
  const lowest = page.locator(".plate");
  await expect(lowest).toContainText("A basis: (2, 0), (0, 2)");
  await lowest.getByRole("slider", { name: "Generator 1" }).focus();
  await page.keyboard.press("ArrowDown");
  await expect(lowest).toContainText("The second coordinates are the multiples of 1.");
  await open(page, "/read/dev.mod.grid.boxes.two-moves");
  const axes = page.locator(".plate").first();
  await expect(axes).toContainText("A box of 1 by 5");
  await axes.getByRole("slider", { name: "The second move" }).focus();
  await page.keyboard.press("ArrowRight");
  await page.keyboard.press("ArrowRight");
  await expect(axes).toContainText("A box of 1 by 3");
  await axes.getByRole("button", { name: "fitting axes" }).click();
  await expect(axes).toContainText("It reaches one point in 3.");
});

test("constants, a matrix and its transpose, areas, halves", async ({ page }) => {
  await open(page, "/read/dev.mod.grid.constants.no-constant-left");
  const constants = page.locator(".plate");
  await expect(constants).toContainText("No constant is free.");
  await constants.getByRole("button", { name: "x″ = y, y″ = x" }).click();
  await expect(constants).toContainText("4 constants are free.");
  await open(page, "/read/dev.mod.grid.similar.one-basis-or-two");
  const similar = page.locator(".plate");
  await similar.getByRole("button", { name: "2, 2, 3" }).click();
  await expect(similar).toContainText("size 2: t − 2");
  await open(page, "/read/dev.mod.grid.integers.smallest-parallelogram");
  const areas = page.locator(".plate");
  await areas.getByRole("button", { name: "begin with B" }).click();
  await expect(areas).toContainText("The area is 7.");
  await areas.getByRole("slider", { name: "The vector v" }).focus();
  await page.keyboard.press("ArrowDown");
  await expect(areas).toContainText("similar over the integers to B");
  await open(page, "/read/dev.ring.circle.halves.nothing-is-last");
  const halves = page.locator(".plate");
  await expect(halves).toContainText("3 common zeros, an odd number");
  await halves.getByRole("button", { name: "t/2", exact: true }).click();
  await expect(halves).toContainText("6 common zeros, an even number");
});
