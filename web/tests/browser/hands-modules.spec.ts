import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("values on six clocks fit together or are refuted, and integers are refuted by clocks", async ({ page }) => {
  await open(page, "/read/dev.mod.scalars.rules.endless-factorials");
  const [fit, endless] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await expect(fit).toContainText("On these clocks your rule multiplies by 10.");
  await fit.getByRole("slider", { name: "What becomes of 1 on 12 hours" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(fit).toContainText("disagree");
  await fit.getByRole("button", { name: "turn back" }).click();
  await expect(fit).toContainText("multiplies by 23");
  await expect(endless).toContainText("The clock with 5! = 120 hours refutes 10.");
  await endless.getByRole("button", { name: /1 · 1!/ }).click();
  await endless.getByRole("slider", { name: "Your integer" }).focus();
  for (let i = 0; i < 11; i++) await page.keyboard.press("ArrowLeft");
  await expect(endless).toContainText("No clock here refutes −1");
});

test("room for a quarter turn, and what is lost", async ({ page }) => {
  await open(page, "/read/dev.mod.scalars.change.room-for-a-quarter-turn");
  const room = page.locator(".plate");
  await expect(room).toContainText("The squares of 2 and 3 are −1.");
  await room.getByRole("slider", { name: "The element" }).focus();
  await page.keyboard.press("ArrowUp");
  await expect(room).toContainText("Your 2 + 2i goes to 3 + 2i");
  await room.getByRole("button", { name: "10 hours" }).click();
  await expect(room).toContainText("make only 50 of the 100 elements");
  await room.getByRole("button", { name: "3 hours", exact: true }).click();
  await expect(room).toContainText("divide by each of them except 0");
  await open(page, "/read/dev.mod.scalars.lost.four-goes-missing");
  const blame = page.locator(".plate");
  await expect(blame).toContainText("6 · 4 = 8 · 3 = 24");
  await blame.getByRole("button", { name: "exchange the two numbers" }).click();
  await expect(blame).toContainText("8 · 3 = 6 · 4 = 24");
  await blame.getByRole("button", { name: "5 on 8" }).click();
  await expect(blame).toContainText("Nothing goes missing.");
});

test("one value, and one module", async ({ page }) => {
  await open(page, "/read/dev.mod.scalars.watts.one-value");
  await expect(page.locator(".plate")).toContainText("On the clock both have 2 elements.");
  await page.locator(".plate").getByRole("button", { name: "2 and 3" }).click();
  await expect(page.locator(".plate")).toContainText("Here the two agree");
  await open(page, "/read/dev.mod.scalars.one-module.forget-the-operator");
  const [sheet, two] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await expect(sheet).toContainText("243 matrices commute with T, and 9 with all of these.");
  await sheet.getByRole("button", { name: "one after another" }).click();
  await expect(sheet).toContainText("27 matrices commute with T, and 27 with all of these.");
  await sheet.getByRole("button", { name: "Row 1, column 3: 1" }).click();
  await expect(sheet.getByRole("button", { name: "Row 1, column 3: 2" })).toBeVisible();
  await expect(two).toContainText("One does not come back.");
  await two.getByRole("button", { name: "all", exact: true }).click();
  await expect(two).toContainText("make all 81 matrices");
});

test("a solution misses, and one multiplication lifts", async ({ page }) => {
  await open(page, "/read/dev.mod.lost.solutions.four-on-the-circle");
  const lift = page.locator(".plate");
  await expect(lift).toContainText("It misses by 1.");
  await lift.getByRole("slider", { name: "Whole turns" }).focus();
  await page.keyboard.press("ArrowLeft");
  await expect(lift).toContainText("It misses by −3.");
  await lift.getByRole("slider", { name: "Which solution" }).focus();
  await page.keyboard.press("ArrowLeft");
  await expect(lift).toContainText("0 lies over the same point");
  await open(page, "/read/dev.mod.lost.projective.one-multiplication");
  const summand = page.locator(".plate");
  await expect(summand).toContainText("5 is in both. The module is projective.");
  await summand.getByRole("button", { name: "2 hours over ℤ/4" }).click();
  await expect(summand).toContainText("No hour is in both.");
});
