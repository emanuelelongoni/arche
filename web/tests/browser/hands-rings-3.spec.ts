import { type Page, expect, test } from "@playwright/test";
import { open } from "./plates";

const plate = (page: Page, slider: string) => page.locator(".plate", { has: page.getByRole("slider", { name: slider, exact: true }) });

test("one pairing of the roots is rational or none, and modulo a prime it splits", async ({ page }) => {
  await open(page, "/read/dev.ring.factoring.quartic.which-pairs");
  const plates = page.locator(".plate", { has: page.getByRole("button", { name: "c = 64" }) });
  await expect(plates).toHaveCount(2);
  await expect(plates.nth(0)).toContainText("irreducible over the rational numbers");
  await plates.nth(0).getByRole("button", { name: "c = 4", exact: true }).click();
  await expect(plates.nth(0)).toContainText("(X² − 2X + 2)");
  await expect(plates.nth(1)).toContainText("Modulo 7 it splits.");
});

test("degrees that are possible for every prime", async ({ page }) => {
  await open(page, "/read/dev.ring.factoring.degree-patterns.two-witnesses");
  const plates = page.locator(".plate", { has: page.locator(".degrees") });
  await expect(plates.nth(0)).toContainText("Only 0 and 4 are left.");
  await plates.nth(1).getByRole("button", { name: "X⁴ + 1" }).click();
  await expect(plates.nth(1)).toContainText("no prime will ever show it");
});

test("heights are pulled with the arrow keys, and a sum of powers is moved", async ({ page }) => {
  await open(page, "/read/dev.ring.factoring.one-edge.a-tilted-line");
  const edge = plate(page, "Height over 0");
  await expect(edge).toContainText("Every polynomial with these heights is irreducible.");
  await edge.getByRole("slider", { name: "Height over 0" }).focus();
  await page.keyboard.press("ArrowUp");
  await expect(edge).toContainText("The line leaves room for a factor of degree 1 or 2.");
  await expect(edge).toContainText("X³ + 8 =");
  const sum = plate(page, "Number of terms");
  await sum.getByRole("button", { name: "moved by 1" }).click();
  await expect(sum).toContainText("X⁴ + 5X³ + 10X² + 10X + 5");
  await expect(sum).toContainText("The sum is irreducible.");
});

test("two reasons to factor, and a root that is a square", async ({ page }) => {
  await open(page, "/read/dev.ring.factoring.capelli.minus-four");
  const power = page.locator(".plate", { has: page.getByRole("button", { name: "X¹² + 4" }) });
  await expect(power).toContainText("X⁶ + 4 is irreducible.");
  await power.getByRole("button", { name: "X¹² + 4" }).click();
  await expect(power).toContainText("X⁶ − 2X³ + 2 and X⁶ + 2X³ + 2");
});

test("the digits of a prime number", async ({ page }) => {
  await open(page, "/read/dev.ring.factoring.prime-digits.read-the-digits");
  const digits = page.locator(".plate", { has: page.getByRole("button", { name: "One digit more" }) });
  await expect(digits).toContainText("2X³ + 2X + 7 is irreducible.");
  await digits.getByRole("button", { name: "121" }).click();
  await expect(digits).toContainText("121 = 11 · 11");
});

test("X is a product, and factors are counted without looking for them", async ({ page }) => {
  await open(page, "/read/dev.ring.factoring.x-itself.two-sheets");
  const sheets = page.locator(".plate", { has: page.getByRole("button", { name: "modulo 30" }) });
  await expect(sheets).toContainText("X = (4X + 3) · (3X + 4)");
  await sheets.getByRole("button", { name: "modulo 9" }).click();
  await expect(sheets).toContainText("irreducible");
  await open(page, "/read/dev.ring.factoring.count.five-equations");
  const count = page.locator(".plate", { has: page.getByRole("button", { name: "a repeated factor" }) });
  await count.getByRole("button", { name: "X⁵ + X² + 1" }).click();
  await expect(count).toContainText("irreducible");
  const cycles = page.locator(".plate", { has: page.locator(".cyclelist") });
  await cycles.getByRole("button", { name: "n = 9" }).click();
  await expect(cycles).toContainText("1 → 2 → 4 → 8 → 7 → 5");
});
