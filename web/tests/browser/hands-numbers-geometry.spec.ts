import { expect, test, type Locator } from "@playwright/test";
import { open } from "./plates";

const press = (at: Locator, name: string) => at.getByRole("button", { name, exact: true }).click();
const key = async (at: Locator, name: string, k: string) => {
  await at.getByRole("slider", { name, exact: true }).focus();
  await at.page().keyboard.press(k);
};

test("two numbers: pulled at the corner, met again in the books, and coins with their partners", async ({ page }) => {
  await open(page, "/read/dev.nt.division.linear-equation.reached-from-two");
  const [steps, books, coins] = [0, 1, 2].map((i) => page.locator(".plate").nth(i));
  await key(steps, "The corner of the rectangle", "ArrowRight");
  await expect(steps).toContainText("46 = 1 · 33 + 13");
  await expect(steps).toContainText("Reached: every integer.");
  await expect(books).toContainText("times 46");
  await press(books, "one is 0");
  await expect(books).toContainText("12 cannot be reached.");
  await coins.getByRole("button", { name: "13, cannot be paid" }).click();
  await expect(coins).toContainText("So the partner 17 − 13 = 4 can be paid, with 1 coin of 4.");
  await press(coins, "both even");
  await expect(coins).toContainText("there is no last one");
});

test("a sheet: its digits forwards and backwards, and the roots at a prime", async ({ page }) => {
  await open(page, "/read/dev.nt.digits.euclid.what-euclid-writes-down");
  const plates = page.locator(".plate");
  await press(plates.nth(0), "a screen, 16 by 9");
  await expect(plates.nth(0)).toContainText("[1; 1, 3, 2]");
  await expect(plates.nth(2)).toContainText("Both sheets are 16 long.");
  await open(page, "/read/dev.nt.padic.hensel.what-will-last");
  const start = page.locator(".plate").nth(1);
  await expect(start).toContainText("4 is more than 2 · 1. There is a root near 1.");
  await press(start, "x² = 5, start 1");
  await expect(start).toContainText("2 is not more than 2 · 1. The theorem says nothing.");
});

test("whole numbers: a number of one's own, its powers, a moved grid, and a prime that splits", async ({ page }) => {
  await open(page, "/read/dev.nt.whole.norm.what-ordinary-integers-know");
  const grid = page.locator(".plate").nth(0);
  await key(grid, "The factor", "ArrowLeft");
  await expect(grid).toContainText("Times 2 + √3: area 1.");
  await expect(grid).toContainText("Every point is reached, also the number 1.");
  await open(page, "/read/dev.nt.whole.powers.which-numbers-are-whole");
  const missed = page.locator(".plate").nth(2);
  await press(missed, "√3");
  await expect(missed).toContainText("is not whole.");
  await press(missed, "√13");
  await key(missed, "The point", "ArrowUp");
  await expect(missed).toContainText("is whole.");
});

test("two coefficients: the places where the equation fails, and the last place from the others", async ({ page }) => {
  await open(page, "/read/dev.nt.quadratic.product.never-alone");
  const board = page.locator(".plate").nth(0);
  await press(board, "one is a square");
  await expect(board).toContainText("It fails nowhere.");
  await press(board, "both negative");
  await expect(board).toContainText(/It fails at (two|four) of the places\./);
});

test("a triangle and its lines: three points on the sides, met again by their areas, and a waterline", async ({ page }) => {
  await open(page, "/read/dev.geo.affine.ceva.masses-and-water");
  const [round, gap, water] = [0, 1, 2].map((i) => page.locator(".plate").nth(i));
  await expect(round).toContainText("The three lines miss each other.");
  await key(round, "The point F", "ArrowLeft");
  await expect(round.getByRole("button", { name: "a quarter, a third, a half" })).toHaveAttribute("aria-pressed", "false");
  await expect(gap).toContainText("of the whole.");
  await press(water, "level with B and C");
  await expect(water).toContainText("have the same height.");
});

test("the dog and the river: the same places are counted, and then enclose a point", async ({ page }) => {
  await open(page, "/read/dev.geo.between.hull.the-dog-is-home");
  const [walk, hull] = [0, 1].map((i) => page.locator(".plate").nth(i));
  await expect(walk).toContainText("The dog swims four times.");
  await press(walk, "on one bank");
  await expect(walk).toContainText("The dog swims not once.");
  await expect(hull.getByRole("button", { name: "on one bank" })).toHaveAttribute("aria-pressed", "true");
});

test("two rails: a common point on the ground, and one at infinity", async ({ page }) => {
  await open(page, "/read/dev.geo.infinity.height.two-rails");
  const lines = page.locator(".plate").nth(0);
  await expect(lines).toContainText("The common point is [0 : 1 : 2].");
  await press(lines, "crossing");
  await expect(lines).toContainText("Its height is not 0,");
});

test("a brooch: the flag is moved by a turn, and by a glide once it is turned over", async ({ page }) => {
  await open(page, "/read/dev.geo.motions.centre.impossible-brooch");
  const flag = page.locator(".plate").nth(1);
  await expect(flag).toContainText("It is a turn");
  await press(flag, "turned over first");
  await expect(flag).toContainText("It is a glide.");
});

test("two tables laid on each other, and a deck that cannot exist", async ({ page }) => {
  await open(page, "/read/dev.geo.projective.order.one-picture-in-common");
  const decks = page.locator(".plate").nth(2);
  const before = await decks.innerText();
  await decks.getByRole("button").last().click();
  await expect.poll(() => decks.innerText()).not.toBe(before);
});
