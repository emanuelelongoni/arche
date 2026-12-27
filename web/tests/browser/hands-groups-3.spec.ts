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
