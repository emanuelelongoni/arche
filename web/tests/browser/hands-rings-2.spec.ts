import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const plates = (page: Page) => page.locator(".plate");
const press = (at: { getByRole: Page["getByRole"] }, name: string) => at.getByRole("button", { name, exact: true }).click();

test("two numbers are zero, and their differences follow", async ({ page }) => {
  await open(page, "/read/dev.ring.quotient.kill.what-else-is-zero");
  const first = plates(page).nth(0);
  for (const n of ["10, zero", "6, zero", "6, zero", "4, zero"]) await press(first, n);
  await expect(first).toContainText("2 is zero, and with it every multiple of 2.");
  await press(first, "0 and 7");
  await expect(first).toContainText("So 7 numbers are left");
  await expect(plates(page).nth(1)).toContainText("An ideal this time.");
});

test("a ring map between two clocks, and an ideal that comes up larger", async ({ page }) => {
  await open(page, "/read/dev.ring.quotient.kill.maps-out");
  await press(plates(page).nth(0), "Go to 12 ones");
  await expect(plates(page).nth(0)).toContainText("Back at 0 on the left, and at 4 on the right.");
  await expect(plates(page).nth(1)).toContainText("more comes up: all multiples of 4");
  await press(plates(page).nth(0), "12 and 4");
  await expect(plates(page).nth(1)).toContainText("The multiples of 4 go down, and the same ones come up.");
});

test("a root is adjoined, and the polynomial goes on to the second part", async ({ page }) => {
  await open(page, "/read/dev.ring.quotient.kill.adjoin-root");
  await press(plates(page).nth(0), "2 + x");
  await expect(plates(page).nth(0)).toContainText("(2 + x) · (1 + x) = 1");
  await press(plates(page).nth(0), "X² + 1, mod 5");
  await expect(plates(page).nth(0)).toContainText("This is no field.");
  await expect(plates(page).nth(1)).toContainText("even so the exchange respects sums and products");
});

test("a pair of remainders goes through three parts", async ({ page }) => {
  await open(page, "/read/dev.ring.crt.pair.which-remainders-occur");
  await expect(plates(page).nth(1)).toContainText("All solutions are −5 + 24k");
  await plates(page).nth(0).getByRole("button", { name: "Remainders 3 and 5: no number" }).click();
  await expect(plates(page).nth(1)).toContainText("cannot be split");
  await press(plates(page).nth(2), "4 and 9");
  await expect(plates(page).nth(0)).toContainText("no place is empty");
});

test("a point is pulled with the keys, and two values at one place are too many", async ({ page }) => {
  await open(page, "/read/dev.ring.interpolation.crt.three-theorems");
  const plate = plates(page).nth(0);
  await plate.getByRole("slider", { name: "Point 2" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("No polynomial goes through these points.");
});
