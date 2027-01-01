import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const plates = (page: Page) => page.locator(".plate");
const press = (at: { getByRole: Page["getByRole"] }, name: string) => at.getByRole("button", { name, exact: true }).click();

test("a die is found from its sums, and hides when only even and odd are told", async ({ page }) => {
  await open(page, "/read/dev.ring.free.monoid.instead-of-exponents");
  const first = plates(page).nth(0);
  await press(first, "only 1 and 9");
  await press(first, "Take them away");
  await expect(first).toContainText("So 1 stands on 3 faces.");
  await press(first, "Take them away");
  await expect(first).toContainText("Nothing is left, and I know the six numbers on your die.");
  await expect(plates(page).nth(1)).toContainText("18 of the 36 sums are even.");
  await press(plates(page).nth(1), "1 1 3 3 5 5");
  await expect(plates(page).nth(1)).toContainText("36 of the 36 sums are even.");
});

test("three people open the safe, and a clock with four hours has a function without a polynomial", async ({ page }) => {
  await open(page, "/read/dev.ring.free.values.do-values-decide");
  const safe = plates(page).nth(1);
  await expect(safe).toContainText("Two people learn nothing about the secret.");
  await safe.getByRole("button", { name: /^Person 5/ }).click();
  await expect(safe).toContainText("the secret is 7");
  const wild = plates(page).nth(2);
  await wild.getByRole("slider").focus();
  await page.keyboard.press("ArrowLeft");
  await press(wild, "1 at 0, and 0 elsewhere");
  await expect(wild).toContainText("No polynomial has these values.");
});

test("a ring is split in two ways, with the same end", async ({ page }) => {
  await open(page, "/read/dev.ring.splitting.finite.local-pieces");
  const ring = plates(page).nth(1);
  for (const n of ["Split with 21", "Split with 6", "Begin again", "Split with 15", "Split with 6"]) await press(ring, n);
  await expect(ring).toContainText("The pieces have the identities 6, 10 and 15.");
  await expect(ring).toContainText("The pieces at the end are the same.");
});

test("an hour is pressed, and a number near a prime", async ({ page }) => {
  await open(page, "/read/dev.ring.free.universal.what-goes-for-x");
  await press(plates(page).nth(0), "s = 5");
  await expect(plates(page).nth(0)).toContainText("5² is 3, but the rule asks for 6.");
  await open(page, "/read/dev.ring.near.checking.bring-a-solution");
  await press(plates(page).nth(0), "near 5");
  await expect(plates(page).nth(0)).toContainText("ℤ/5 is left.");
});
