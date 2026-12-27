import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const plates = (page: Page) => page.locator(".plate");
const press = (at: { getByRole: Page["getByRole"] }, name: string) => at.getByRole("button", { name, exact: true }).click();

test("a place is moved onto a zero, and its mirror image follows", async ({ page }) => {
  await open(page, "/read/dev.ring.points.first.what-is-a-value");
  const plate = plates(page).nth(1);
  await press(plate, "X² − 4X + 5");
  await plate.getByRole("slider").focus();
  await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("The polynomial is zero at both.");
});

test("three tents are pulled until they have no common zero", async ({ page }) => {
  await open(page, "/read/dev.ring.points.functions.a-space-from-its-ring");
  const plate = plates(page).nth(0);
  await expect(plate).toContainText("The three have common zeros.");
  await plate.getByRole("slider", { name: "The top of function 2" }).focus();
  for (let i = 0; i < 3; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("The three have no common zero.");
});

test("two fractions are glued", async ({ page }) => {
  await open(page, "/read/dev.ring.spec.glue.three-ways");
  const plate = plates(page).nth(1);
  await expect(plate).toContainText("The element is 11.");
  await press(plate, "ℤ/6");
  await expect(plate).toContainText("The element is 5.");
});

test("a set of primes is closed until (0) comes in", async ({ page }) => {
  await open(page, "/read/dev.ring.spec.touching.what-odd-primes-know");
  const plate = plates(page).nth(0);
  await expect(plate).toContainText("So the set is closed.");
  await press(plate, "the point (0)");
  await expect(plate).toContainText("Every point touches the set.");
});

test("points are chosen, and their idempotent is found", async ({ page }) => {
  await open(page, "/read/dev.ring.spec.pieces.two-islands");
  await plates(page).nth(2).getByRole("button", { name: /^at 3/ }).click();
  await expect(plates(page).nth(2)).toContainText("e = 25, and only this one.");
});
