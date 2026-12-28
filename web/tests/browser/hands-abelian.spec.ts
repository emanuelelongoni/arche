import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const read = (id: string) => `/read/dev.grp.abelian.${id}`;
const plate = (page: Page, slider: string) => page.locator(".plate", { has: page.getByRole("slider", { name: slider, exact: true }) });

test("the trade at each prime, and a better partner", async ({ page }) => {
  await open(page, read("exponent.hundred-factors"));
  const columns = plate(page, "The modulus");
  await expect(columns.getByRole("img")).toHaveAttribute("aria-label", /^The order of a is 24, the order of b is 40, .* has the order 120$/);
  await columns.getByRole("button", { name: "put c in the place of a" }).click();
  await expect(columns.getByRole("img")).toHaveAttribute("aria-label", /^The order of a is 120/);
  await open(page, read("splitting.a-bad-partner"));
  const partners = plate(page, "The modulus");
  await expect(partners).toContainText("Each product appears twice.");
  await partners.getByRole("button", { name: "take 7" }).click();
  await expect(partners).toContainText("Each product appears once.");
});

test("two lists are compared, and boxes are laid in boxes", async ({ page }) => {
  await open(page, read("two-lists.counting-solutions"));
  const lists = plate(page, "Factor 1 of the first group");
  await lists.getByRole("button", { name: "64 elements" }).click();
  await expect(lists).toContainText("Two different groups.");
  await open(page, read("inside.boxes-in-boxes"));
  const fit = plate(page, "The prime");
  await expect(fit.getByRole("img")).toHaveAttribute("aria-label", "The rows of G are 3, 1, 1, and those of K are 2, 2");
  await fit.getByRole("slider", { name: "Boxes in the second factor of G" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(fit.getByRole("img")).toHaveAttribute("aria-label", "The rows of G are 3, 2, 1, and those of K are 2, 2");
});

test("Berta gets four coins in two moves", async ({ page }) => {
  await open(page, read("matrix.four-friends"));
  const coins = plate(page, "Anna's coins at the beginning");
  await coins.getByRole("slider").focus();
  while (!(await coins.getByRole("group", { name: /^Coins: Anna 4,/ }).count())) await page.keyboard.press("ArrowRight");
  await coins.getByRole("button", { name: /^Anna gives/ }).click();
  await coins.getByRole("button", { name: "takes one from each" }).click();
  await coins.getByRole("button", { name: /^Berta takes/ }).click();
  await expect(coins.getByRole("group", { name: "Coins: Anna 0, Berta 4, Carla 0, Dora 0" })).toBeVisible();
});

test("a subgroup is tapped, and its partner answers", async ({ page }) => {
  await open(page, read("turned-over.the-same-from-behind"));
  const over = plate(page, "Elements of the first factor");
  await expect(over).toContainText("H is C2 × C4, and the quotient by it is C2.");
  await over.getByRole("button", { name: "Subgroup with 1 element, matrix 4 0, 0 4" }).focus();
  await page.keyboard.press("Enter");
  await expect(over).toContainText("H is trivial, and the quotient by it is C4 × C4.");
  await expect(over).toContainText("The partner is C4 × C4, and the quotient by it is trivial.");
});

test("tables are thrown and counted, and boxes are cut", async ({ page }) => {
  await open(page, read("random.coin-table"));
  const tables = plate(page, "Rows and columns");
  await expect(tables).toContainText("No table has been thrown yet.");
  await tables.getByRole("button", { name: "Throw 1000 tables" }).click();
  await tables.getByRole("button", { name: "Throw 10 tables" }).click();
  await expect(tables).toContainText("1010 tables so far.");
  await tables.getByRole("button", { name: "powers of 3" }).click();
  await expect(tables).toContainText("No table has been thrown yet.");
  await open(page, read("polynomials.one-formula"));
  const cut = plate(page, "Boxes in the first row");
  await expect(cut).toContainText("The quotient has the type (3, 2, 1).");
  await cut.getByRole("button", { name: "Row 1, 4 boxes" }).click();
  await expect(cut).toContainText("There are 2 pairs");
  await cut.getByRole("button", { name: "Go on with what is left" }).click();
  await expect(cut).toContainText("Cuts so far: p2");
});
