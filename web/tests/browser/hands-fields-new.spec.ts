import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("two polynomials break each other into equally many pieces", async ({ page }) => {
  await open(page, "/read/dev.fld.adjoin.reciprocity.three-and-three");
  const plate = page.locator(".plate").first();
  const choose = (which: string, n: number) => plate.getByRole("group", { name: `The polynomial for the ${which}` }).getByRole("button").nth(n).click();
  await expect(plate).toContainText("2 numbers, so 2 pieces on both sides.");
  await choose("rows", 8);
  await choose("columns", 2);
  await expect(plate).toContainText("3 numbers, so 3 pieces on both sides.");
  await choose("columns", 0);
  await expect(plate).toContainText("The common divisor 2 of the degrees does not exclude help, but there is none.");
});

test("exchanging two numbers leads to another island", async ({ page }) => {
  await open(page, "/read/dev.fld.adjoin.all-roots.numberings-that-obey");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("2 islands of 3. All roots cost 3.");
  for (const n of [1, 2]) await plate.getByRole("button", { name: `The root with the number ${n}` }).press("Enter");
  await expect(plate).toContainText("On your island it is false that x₂ = x₁² − 2.");
});

test("a real sum does not always give a real factor", async ({ page }) => {
  await open(page, "/read/dev.ana.complex.fundamental-algebra.unseen-roots");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("One real factorisation.");
  await plate.getByRole("button", { name: "a trap" }).click();
  await expect(plate).toContainText("But their product is not real");
  await plate.getByRole("button", { name: "four real roots" }).click();
  await expect(plate).toContainText("Three real factorisations.");
});

test("a plane over a small field is full after p + 1 lines", async ({ page }) => {
  await open(page, "/read/dev.fld.adjoin.one-root-each.one-round");
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "2 numbers" }).click();
  await expect(plate).toContainText("One line, and 2 points are missed.");
  for (const at of ["1, 0", "0, 1"]) await plate.getByRole("button", { name: `The point ${at}` }).press("Enter");
  await expect(plate).toContainText("3 lines fill the plane.");
});

test("the solutions of a power equation are a field only sometimes", async ({ page }) => {
  await open(page, "/read/dev.fld.power.one-field.eight-elements");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("4 solutions. They are no field.");
  await plate.getByRole("button", { name: "8 elements" }).click();
  await expect(plate).toContainText("They form a field.");
});

test("both rings of beads turn when the element is squared", async ({ page }) => {
  await open(page, "/read/dev.fld.power.digits.beads-on-a-ring");
  const plate = page.locator(".plate").first();
  const digits = plate.getByRole("group", { name: "The digits of the exponent" });
  await expect(digits).toHaveText("100");
  await plate.getByRole("button", { name: "Square it" }).click();
  await expect(digits).toHaveText("010");
});

test("an irreducible rule need not be the longest", async ({ page }) => {
  await open(page, "/read/dev.fld.power.longest-sequence.five-cards");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("It repeats after only 5 cards. The longest possible would be 15.");
  await plate.getByRole("button", { name: "5 places back" }).click();
  await plate.getByRole("button", { name: "1 before" }).click();
  await plate.getByRole("button", { name: "3 before" }).click();
  await expect(plate).toContainText("31 cards, the longest possible.");
});

test("no classes use up a division ring with 64 elements", async ({ page }) => {
  await open(page, "/read/dev.ring.witt.wedderburn.no-finite-quaternions");
  const plate = page.locator(".plate").first();
  for (let i = 0; i < 2; i++) await plate.getByRole("button", { name: "One class of 21 more" }).click();
  for (let i = 0; i < 2; i++) await plate.getByRole("button", { name: "One class of 9 more" }).click();
  await expect(plate).toContainText("2 left over.");
  await expect(plate).toContainText("Each size is a multiple of 3. But 62 is not.");
});

test("ruler and compass: the circle answers to the keyboard, and doubling joins corners", async ({ page }) => {
  await open(page, "/read/dev.fld.draw.criterion.what-a-stroke-solves");
  await page.getByRole("button", { name: "x² − 2x + 1 = 0" }).click();
  await expect(page.getByText("The circle touches the axis at 1.")).toBeVisible();
  await page.getByRole("slider", { name: "The end of the diameter" }).press("ArrowUp");
  await expect(page.getByText("The circle misses the axis. There is no real solution.")).toBeVisible();
  await open(page, "/read/dev.geo.constructions.seventeen.which-corners-belong-together");
  await expect(page.getByText("8 of 16 corners belong together.")).toBeVisible();
  await page.getByRole("button", { name: "13 corners" }).click();
  await expect(page.getByText("12 of 12 corners belong together.")).toBeVisible();
});

test("separable: one polynomial in several characteristics, and generators that are packed", async ({ page }) => {
  await open(page, "/read/dev.fld.layers.equal-multiplicity.six-three-two");
  await page.getByRole("group", { name: "The polynomial" }).getByRole("button").first().click();
  await expect(page.getByText("Three different roots, each twice.")).toBeVisible();
  await page.getByRole("button", { name: "modulo 3" }).click();
  await expect(page.getByText("Two different roots, each three times.")).toBeVisible();
  await open(page, "/read/dev.fld.layers.generators.one-number-for-two");
  await expect(page.getByText("2 chosen, 1 necessary.")).toBeVisible();
  await page.getByRole("button", { name: "c + i" }).click();
  await expect(page.getByText("3 chosen, 2 necessary.")).toBeVisible();
});

test("galois: the ten fields answer to a number and to a symmetry, and an order is refused", async ({ page }) => {
  await open(page, "/read/dev.fld.galois.correspondence.two-missing-fields");
  const terms = page.getByRole("group", { name: "The terms of the number" });
  await expect(page.getByText("c + ic has 4 different images, so its degree is 4.")).toBeVisible();
  await terms.getByRole("button", { name: "i", exact: true }).click();
  await expect(page.getByText("Only the identity fixes it, and it generates the whole field.")).toBeVisible();
  await open(page, "/read/dev.fld.between.middle-symmetries.twins");
  await page.getByRole("button", { name: "The field √2, i" }).press("Enter");
  await expect(page.getByText("ℚ(√2, i) is carried to itself.")).toBeVisible();
  await open(page, "/read/dev.fld.between.one-square-root.three-corners");
  await expect(page.getByText("The sum has 2 different images, so the degree 2.")).toBeVisible();
  await page.getByRole("button", { name: "Corner 4" }).click();
  await expect(page.getByText("The sum has 6 different images, so the degree 6.")).toBeVisible();
});

test("the group of an equation: a term is subtracted, and other choices redraw the plates", async ({ page }) => {
  await open(page, "/read/dev.fld.equation.symmetric.whole-sums");
  const back = page.getByRole("button", { name: "From the beginning" });
  await expect(back).toBeDisabled();
  await page.getByRole("button", { name: "Subtract it" }).click();
  await expect(back).toBeEnabled();
  await open(page, "/read/dev.fld.equation.galois-table.six-orders");
  await page.getByRole("button", { name: "Value 2", exact: true }).press("Enter");
  await expect(page.getByRole("button", { name: "Value 2", exact: true })).toHaveAttribute("aria-pressed", "true");
  await open(page, "/read/dev.fld.inverse-galois.resolvent.three-colours");
  await page.getByRole("group", { name: "The group" }).getByRole("button", { name: "even ones" }).click();
  await expect(page.getByRole("button", { name: "even ones" })).toHaveAttribute("aria-pressed", "true");
});

test("the reader's own equation goes along from one reading to the next", async ({ page }) => {
  await open(page, "/read/dev.fld.equation.symmetric.whole-sums");
  for (const [name, key, n] of [["The coefficient q", "ArrowRight", 9], ["The coefficient r", "ArrowRight", 13]] as const) {
    const at = page.getByRole("slider", { name });
    await at.focus();
    for (let i = 0; i < n; i++) await at.press(key);
  }
  await expect(page.getByRole("slider", { name: "The coefficient r" })).toHaveAttribute("aria-valuenow", "12");
  await open(page, "/read/dev.fld.inverse-galois.resolvent.three-colours");
  await expect(page.getByRole("slider", { name: "The coefficient q" })).toHaveAttribute("aria-valuenow", "8");
  await page.getByRole("button", { name: "Show", exact: true }).click();
  await expect(page.getByText("12 symmetries: the even permutations.")).toBeVisible();
});
