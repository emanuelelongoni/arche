import { expect, test, type Locator, type Page } from "@playwright/test";

/** Open a reading, and wait until every plate has come alive. */
async function open(page: Page, id: string) {
  await page.goto(`/read/dev.grp.foundations.${id}`);
  await page.waitForFunction(() => {
    const said = [...document.querySelectorAll(".plate .big")];
    return said.length > 0 && said.every((x) => Object.keys(x).some((k) => k.startsWith("__react")));
  });
}
const plate = (page: Page, n: number) => page.locator(".plate").nth(n);
const press = (p: Locator, name: string | RegExp) => p.getByRole("button", { name, exact: true }).click();
async function keys(p: Locator, slider: string, key: string, times = 1) {
  const s = p.getByRole("slider", { name: slider, exact: true });
  await s.focus();
  for (let i = 0; i < times; i++) await s.press(key);
}

test("two steps of the reader go through the text: the order, the way back, the inverse of the product", async ({ page }) => {
  await open(page, "units-of-a-monoid.undo");
  await expect(plate(page, 0)).toContainText("They differ at 1, which goes to 1 the one way and to 3 the other.");
  // 1 and 2 now both go to 3 in the first step.
  await keys(plate(page, 0), "Where g sends 1", "ArrowRight");
  await expect(plate(page, 1)).toContainText("The step g sends both 1 and 2 to 3, and nothing to 2. It cannot be undone.");
  await expect(plate(page, 2)).toContainText("There is no way back to compare.");
  await press(plate(page, 2), "two exchanges apart");
  await expect(plate(page, 0)).toContainText("For yours the order does not matter.");
  await press(plate(page, 3), "8");
  await expect(plate(page, 3)).toContainText("All are divisible by 4, because 4 divides both 8 and 12.");
});

test("brackets are moved to the left, and an exponent that does not notice the order", async ({ page }) => {
  await open(page, "generalised-associativity.any-bracketing");
  const p = plate(page, 0);
  await expect(p.locator(".big")).toHaveText("a(b((cd)e))");
  await press(p, "Use the law at the product between b and c");
  await expect(p.locator(".big")).toHaveText("a((b(cd))e)");
  for (let i = 0; i < 6 && (await p.locator("[data-open]").count()); i++) await p.locator("[data-open]").first().press("Enter");
  await expect(p.locator(".big")).toHaveText("(((ab)c)d)e");
  await expect(p).toContainText("This is the goal L");
  await keys(plate(page, 1), "The exponent", "ArrowRight", 4);
  await expect(plate(page, 1)).toContainText("The equation holds for 36 of the 36 pairs, and 18 pairs commute.");
});

test("a table of the reader: one change makes a group, and the later part speaks of the same table", async ({ page }) => {
  await open(page, "one-sided-axioms.how-little");
  await expect(plate(page, 0)).toContainText("p does something from the right: qp = p.");
  await press(plate(page, 0), "q times p is p");
  await press(plate(page, 0), "q times q is q");
  await expect(plate(page, 0)).toContainText("This is a group.");
  await expect(plate(page, 1)).toContainText("Nobody had to ask for an identity.");
});

test("the dial of the reader, and circles and tails", async ({ page }) => {
  await open(page, "order-of-power.come-back");
  await keys(plate(page, 0), "Hours in one step", "ArrowRight", 3);
  await expect(plate(page, 0)).toContainText("After 3 steps you are back.");
  await expect(plate(page, 1)).toContainText("Steps of 4 visit the same hours, the multiples of 4. Steps of 4 run the same way backwards.");
  await expect(plate(page, 2)).toContainText("They are 0, 3, 6, 9, since gcd(12, 8) = 4.");
  await open(page, "order-divides-group-order.circles");
  await press(plate(page, 0), "14");
  await expect(plate(page, 0).locator(".big")).toHaveText("4 circles of 2: 8 = 4 · 2.");
  await expect(plate(page, 1)).toContainText("9 residues never come back.");
  await press(plate(page, 1), "5");
  await expect(plate(page, 1)).toContainText("No walk has a tail.");
});

test("a set of the reader is filled up to a subgroup, and two subgroups are compared", async ({ page }) => {
  await open(page, "subgroup-tests.what-to-check");
  const p = plate(page, 0);
  await press(p, "the clock with 12 hours");
  for (let i = 0; i < 12 && (await p.getByRole("button", { name: "Put in what is missing" }).isEnabled()); i++) await press(p, "Put in what is missing");
  await expect(p.locator(".big")).toHaveText("H is a subgroup with 6 elements.");
  await expect(plate(page, 1)).toContainText("Their product (1 2)(1 3) = (1 3 2) is in neither.");
  await plate(page, 1).getByRole("button", { name: "The subgroup e, (1 2 3), (1 3 2)", exact: true }).press("Enter");
  await expect(plate(page, 1)).toContainText("H = e, (1 2 3), (1 3 2)");
});

test("books, joins and partners", async ({ page }) => {
  await open(page, "generated-subgroup.what-you-can-reach");
  await press(plate(page, 0), "2 ↔ 3");
  await expect(plate(page, 0)).toContainText("So there are 2 · 6 = 12.");
  await expect(plate(page, 1)).toContainText("The products hk give 4, for example not (1 2 3).");
  await open(page, "even-order-has-involution.left-alone");
  await press(plate(page, 0), "multiplying modulo n");
  await expect(plate(page, 0)).toContainText("1, 3, 5 and 7 stay alone.");
  await expect(plate(page, 1)).toContainText("The product of all is 1.");
  await keys(plate(page, 2), "The number to be tested", "ArrowRight");
  await expect(plate(page, 2)).toContainText("7! = 0 modulo 8.");
});
