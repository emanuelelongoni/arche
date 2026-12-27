import { type Page, expect, test } from "@playwright/test";
import { open } from "./plates";

const plate = (page: Page, button: string) => page.locator(".plate", { has: page.getByRole("button", { name: button, exact: true }) });

test("contents: a product with whole coefficients, and the one coefficient that stays", async ({ page }) => {
  await open(page, "/read/dev.ring.content.descend.hidden-six");
  const hidden = plate(page, "all divisible by 6");
  await expect(hidden).toContainText("The product is not whole at X².");
  await hidden.getByRole("slider", { name: "Coefficient of h at X to the power 1" }).focus();
  for (let i = 0; i < 6; i++) await page.keyboard.press("ArrowLeft");
  await expect(hidden).toContainText("The product is whole, and h = 6 · (X² + 1).");
  const table = plate(page, "4 is not prime");
  await expect(table).toContainText("2 does not divide the coefficient of gh at X².");
  await table.getByRole("button", { name: "4 is not prime" }).click();
  await expect(table).toContainText("4 divides all coefficients of gh, but not all of g and not all of h.");
});

test("two kinds of factors, and a quotient that is doubled", async ({ page }) => {
  await open(page, "/read/dev.ring.content.inheritance.two-kinds");
  const lines = plate(page, "X³ − 8");
  await expect(lines).toContainText("2 · 3 · (X + 2) · (X + 3)");
  await lines.getByRole("button", { name: "X³ − 8" }).click();
  await expect(lines).toContainText("On the line 2 both X − 2 and X² + 2X + 4 are 0 at 0.");
  await open(page, "/read/dev.ring.euclid.nineteen-principal.double-the-quotient");
  const quotient = plate(page, "another gap");
  await expect(quotient).toContainText("So 2b − δa is 0, and of no use.");
  await quotient.getByRole("button", { name: "in a disc" }).click();
  await expect(quotient).toContainText("z lies in a disc.");
});

test("turns that never close, and two angles that are related", async ({ page }) => {
  await open(page, "/read/dev.ring.gauss.directions.never-again");
  const turns = plate(page, "a diagonal");
  await expect(turns).toContainText("One never looks in the first direction again.");
  await turns.getByRole("button", { name: "a diagonal" }).click();
  await expect(turns).toContainText("After 8 times one looks in the first direction again.");
  const both = plate(page, "8 + i and 3 + 2i");
  await expect(both).toContainText("8 turns by the angle of 2 + i and 8 turns by the angle of 3 + i lead back.");
  await both.getByRole("button", { name: "2 + i and 3 + 2i" }).click();
  await expect(both).toContainText("No turns by the two lead back together.");
});

test("a largest ideal that avoids a set", async ({ page }) => {
  await open(page, "/read/dev.ring.gcd.prime-criterion.worst-exception");
  const avoid = plate(page, "12, only 1 and 2");
  await expect(avoid).toContainText("(3) and (5) cannot be enlarged. Both are prime.");
  await avoid.getByRole("button", { name: "Leave only 1 and 2 in S" }).click();
  await expect(avoid).toContainText("(4) cannot be enlarged, and it is not prime.");
});

test("repeated factors, over the rational numbers and modulo a prime", async ({ page }) => {
  await open(page, "/read/dev.ring.multiple.remove.nobody-looked");
  const plates = page.locator(".plate", { has: page.getByRole("slider", { name: "Exponent of X", exact: true }) });
  await expect(plates.nth(0)).toContainText("f/D = (X + 1) · (X² − X − 1)");
  await expect(plates.nth(1)).toContainText("f/D = X + 1");
  await plates.nth(1).getByRole("slider", { name: "The prime" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(plates.nth(1)).toContainText("No exponent is divisible by 3.");
  const touch = plate(page, "X³ − 3X + 2");
  await touch.getByRole("slider", { name: "The constant q" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(touch).toContainText("1 is a double root.");
});

test("zeros on a grid, and the primes at which two polynomials meet", async ({ page }) => {
  await open(page, "/read/dev.ring.poly.grid.put-in-numbers");
  const grid = plate(page, "a circle");
  await expect(grid).toContainText("12 zeros of 36 points. The bound is 2 · 6 = 12.");
  await grid.getByRole("button", { name: "X² − X, side 2" }).click();
  await grid.getByRole("button", { name: "Take a hundred" }).click();
  await expect(grid).toContainText("Of 100 tests 100 noticed nothing.");
  await open(page, "/read/dev.ring.roots.resultant.nobody-finds-them");
  const plates = page.locator(".plate", { has: page.getByRole("button", { name: "a root in common" }) });
  await plates.nth(1).getByRole("button", { name: "three primes" }).click();
  await expect(plates.nth(1)).toContainText("They meet at the primes 2, 3, 5, and at no other.");
  await plates.nth(0).getByRole("button", { name: "a root in common" }).click();
  await expect(plates.nth(0)).toContainText("The only common root is the root of X + 2.");
});
