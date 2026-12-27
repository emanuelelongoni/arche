import { expect, test } from "@playwright/test";
import { open } from "./plates";

const at = (name: string) => `/read/dev.grp.actions.${name}`;

test("the reader's own subgroup: its cosets move, and right cosets have no rule", async ({ page }) => {
  await open(page, at("coset-action.every-transitive-action"));
  const plates = page.locator(".plate", { has: page.getByRole("group", { name: "Which subgroup is H" }) });
  await expect(plates).toHaveCount(2);
  await expect(plates.nth(0)).toContainText("This is (1 3) H (1 3), and not H.");
  await expect(plates.nth(1)).toContainText("For (1 2 3) the rule has no meaning.");
  // A choice in one place holds in the other.
  await plates.nth(0).getByRole("group", { name: "Which subgroup is H" }).getByRole("button", { name: "⟨(1 2 3)⟩" }).click();
  await expect(plates.nth(1)).toContainText("Your H is normal.");
});

test("an orbit is pulled apart by a point, also with the keys", async ({ page }) => {
  await open(page, at("orbit-map.fibres-are-cosets"));
  const plate = page.locator(".plate", { hasText: "Pull x and y to any two points." });
  await expect(plate).toContainText("2 elements carry 1 to 2.");
  await plate.getByRole("button", { name: "two pairs" }).click();
  await expect(plate.locator(".big")).toBeVisible();
  await expect(plate).not.toContainText("undefined");
});

test("weights with the sum 1 free the result from the origin", async ({ page }) => {
  await open(page, at("torsor.points-without-origin"));
  const plate = page.locator(".plate", { hasText: "the two origins O and O′" });
  await expect(plate).toContainText("They arrive at two different points.");
  await plate.getByRole("slider", { name: "The weight of C" }).focus();
  await page.keyboard.press("ArrowLeft");
  await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("Both arrive at the same point.");
});

test("columns turn, and a choice of whole columns stays", async ({ page }) => {
  await open(page, at("lucas-congruence.rings-of-beads"));
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "Row 1, column 1" }) });
  await expect(plate).toContainText("It is back after 3 turns.");
  for (const c of [3, 4]) await plate.getByRole("button", { name: `Row 1, column ${c}` }).click();
  await plate.getByRole("button", { name: "Row 3, column 1" }).click();
  await expect(plate).toContainText("It consists of 1 whole column.");
});

test("fractions are pressed until the sum is 1, and the sum belongs to a group or not", async ({ page }) => {
  await open(page, at("orbit-counting.commuting"));
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "One step back" }) });
  await plate.getByRole("button", { name: "1/3", exact: true }).click();
  await plate.getByRole("button", { name: "1/6", exact: true }).click();
  await expect(plate).toContainText("They are those of S₃.");
});

const sylow = (name: string) => `/read/dev.grp.sylow.${name}`;

test("the reader's own set is cut into cosets of what keeps it in its place", async ({ page }) => {
  await open(page, sylow("existence.full-power-subgroup"));
  const plate = page.locator(".plate", { hasText: "Put a set S together" });
  await expect(plate).toContainText("S has 12/1 = 12 translates");
  await plate.getByRole("button", { name: "(1 2 3)", exact: true }).click();
  await plate.getByRole("button", { name: "(1 4)(2 3)", exact: true }).click();
  await expect(plate).toContainText("S is a subgroup, and it is its own stabiliser.");
});

test("a matrix chosen once moves the lines, and further down their pairings", async ({ page }) => {
  await open(page, sylow("flags.what-each-one-belongs-to"));
  const plates = page.locator(".plate", { has: page.getByRole("button", { name: "the slide s" }) });
  await plates.nth(0).getByRole("button", { name: "the slide s" }).click();
  await expect(plates.nth(0)).toContainText("It is a slide along the horizontal line, of order 3.");
  await expect(plates.nth(1)).toContainText("No pairing stays.");
  await plates.nth(0).getByRole("slider", { name: "Entry in the second row, second column" }).focus();
  await page.keyboard.press("ArrowLeft");
  await expect(plates.nth(0)).toContainText("Not invertible.");
});

test("the rules of two letters collapse for a wrong exponent", async ({ page }) => {
  await open(page, sylow("order-pq.how-many-groups"));
  const plate = page.locator(".plate", { hasText: "Now it stands in the third rule." });
  await expect(plate).toContainText("21 elements are left.");
  await plate.getByRole("slider", { name: "The exponent s" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("3 elements are left.");
});

test("the four tests stop at the numbers they cannot exclude", async ({ page }) => {
  await open(page, sylow("simple-orders.what-a-number-forbids"));
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "The next silent number" }) });
  await expect(plate).toContainText("No. Test 4 says so.");
  for (const n of [56, 60]) {
    await plate.getByRole("button", { name: "The next silent number" }).click();
    await expect(plate.getByRole("slider")).toHaveText(String(n));
  }
  await expect(plate).toContainText("here there is a simple group, A₅");
});

test("of the six numbers for t only three are possible", async ({ page }) => {
  await open(page, "/read/dev.grp.small-simple.one-six-eight.eight-points");
  const plate = page.locator(".plate", { hasText: "The arrows are q." });
  await expect(plate).toContainText("this t does not lie in a simple group");
  await plate.getByRole("slider", { name: "The number k" }).focus();
  await page.keyboard.press("ArrowRight");
  await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("t is even");
});
