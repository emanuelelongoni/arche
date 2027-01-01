import { expect, test } from "@playwright/test";
import { open } from "./plates";

const L = "/read/dev.logic.";

test("the night that was made is played again, and the seat decides who can win", async ({ page }) => {
  await open(page, `${L}sentences.quantifiers.always-awake`);
  const [night, game] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  const cell = (plate: typeof night, at: RegExp) => plate.getByRole("button", { name: at });
  for (const x of ["Ada", "Dan"]) await cell(night, new RegExp(`${x}, hour 3`)).click();
  await expect(night.locator(".big")).toHaveText("It is false.");
  await game.getByRole("button", { name: "I doubt it", exact: true }).click();
  await cell(game, /Ada, hour 3/).click();
  await expect(game.locator(".big")).toHaveText("You have won.");
});

test("a refused step is allowed without the condition, and every number is zero", async ({ page }) => {
  await open(page, `${L}sentences.rules.every-number-is-zero`);
  const plate = page.locator(".plate").first();
  const press = (name: string) => plate.getByRole("button", { name, exact: true }).click();
  await press("x was arbitrary");
  await expect(plate.locator(".big")).toContainText("Refused.");
  for (const name of ["without it", "x was arbitrary", "end the assumption", "x was arbitrary", "insert 0", "use that 0 = 0"]) await press(name);
  await expect(plate.locator(".big")).toHaveText("Every number is zero.");
});

test("one painted house gives every house a name", async ({ page }) => {
  await open(page, `${L}sentences.symmetry.which-hand`);
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "which house comes next", exact: true }).click();
  await expect(plate.locator(".big")).toHaveText("Every house has a name.");
  await plate.getByRole("button", { name: "House 1, painted", exact: true }).click();
  await expect(plate.locator(".big")).toHaveText("8 symmetries, with the one that moves nothing.");
});

test("a claim that is made decides which cards must be turned", async ({ page }) => {
  await open(page, `${L}sentences.values.four-cards`);
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "a vowel exactly if even", exact: true }).click();
  await expect(plate.locator(".big")).toHaveText("Turn E, K, 4 and 7.");
});

test("a book that is bound twice is found on the shelf", async ({ page }) => {
  await open(page, `${L}objects.universes.bound-into-itself`);
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "Bind all 2", exact: true }).click();
  await expect(plate.locator(".big")).toContainText("3 books");
  await plate.getByRole("button", { name: "Bind nothing", exact: true }).click();
  await expect(plate).toContainText("It stands on the shelf already.");
  await expect(plate.locator(".big")).toContainText("3 books");
});
