import { expect, test, type Locator, type Page } from "@playwright/test";
import { open } from "./plates";

const plate = (page: Page, n: number) => page.locator(".plate").nth(n);
const press = (p: Locator, name: string) => p.getByRole("button", { name, exact: true }).click();

test("a table that the reader fills in: how many are left, and which belong to groups", async ({ page }) => {
  await open(page, "/read/dev.grp.foundations.cayley-table-latin.each-once");
  const p = plate(page, 0);
  await expect(p).toContainText("56 tables are possible from here.");
  await expect(p).toContainText("Only 6 of them belong to groups.");
  await press(p, "five, with aa = e");
  await expect(p).toContainText("None of them belongs to a group.");
  await press(p, "the table above");
  await expect(p).toContainText("It does not belong to a group: (aa)b = b, but a(ab) = d.");
  await press(p, "four symbols");
  // The first touch puts e at the place of aa, the second b.
  await press(p, "Row a, column a: empty");
  await press(p, "Row a, column a: e");
  await expect(p).toContainText("One table is possible from here.");
  await expect(p).toContainText("Besides e, 1 element has the square e.");
});

test("near 1, and a unit in the parts of its modulus", async ({ page }) => {
  await open(page, "/read/dev.grp.homs.cyclic-unit-groups.which-moduli");
  const p = plate(page, 0);
  await expect(p).toContainText("exactly 2, 3, 4 and 5 times");
  await press(p, "3 for 2");
  await expect(p).toContainText("For p = 2 the rule asks for j ≥ 2");
  await press(p, "8 for 3");
  await expect(p).toContainText("8 is not 1 modulo 3.");
  const q = plate(page, 1);
  await expect(q).toContainText("The least common multiple of 4 and 3 is 12.");
  await press(q, "2 modulo 27");
  await expect(q).toContainText("The group is cyclic. 6 units have all units as their powers");
});
