import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("two polynomials break each other into equally many pieces", async ({ page }) => {
  await open(page, "/read/dev.fld.adjoin.reciprocity.three-and-three");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("3 numbers, so 3 pieces on both sides.");
  await plate.getByRole("group", { name: "The polynomial for the columns" }).getByRole("button").first().click();
  await expect(plate).toContainText("The common divisor 2 of the degrees would have allowed help.");
});

test("exchanging two numbers leads to another island", async ({ page }) => {
  await open(page, "/read/dev.fld.adjoin.all-roots.numberings-that-obey");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("2 islands of 3. All roots cost 3.");
  for (const n of [1, 2]) await plate.getByRole("button", { name: `The root with the number ${n}` }).press("Enter");
  await expect(plate).toContainText("Now you are on another island");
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
