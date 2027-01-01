import { expect, test } from "@playwright/test";
import { open } from "./plates";

const read = (id: string) => `/read/dev.prob.chance.${id}`;

test("symmetries that one trusts fix the chance of a sum", async ({ page }) => {
  await open(page, read("symmetry.nine-or-ten"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("There are 21 orbits.");
  await plate.getByRole("button", { name: "turn the red die" }).click();
  await expect(plate).not.toContainText("There are 21 orbits.");
  await expect(plate).not.toContainText("Anything from 0 to 1.");
});

test("stakes cannot move the average", async ({ page }) => {
  await open(page, read("tail-sum.double-until-you-win"));
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "double", exact: true }).click();
  await expect(plate).toContainText("The average is 0.");
  await plate.getByRole("slider", { name: "The first stake" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("The average is 0.");
});

test("a dart thrown by a coin stops", async ({ page }) => {
  await open(page, read("one-coin.three-friends"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Say yes with the chance 0.333.");
  for (let i = 0; i < 60 && !/Yes|No\b/.test(await plate.locator(".big").first().innerText()); i++) await plate.getByRole("button", { name: /^Toss/ }).click();
  await expect(plate.locator(".big").first()).toContainText(/Yes|No/);
});

test("one forbidden pair takes all the weight, none takes nothing", async ({ page }) => {
  await open(page, read("endless.whatever-comes"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("27 of 64 words");
  await expect(plate).toContainText("For ever: the chance is zero.");
  await plate.getByRole("button", { name: "heads, tails" }).click();
  await expect(plate).toContainText("Chance one, and nothing is forbidden.");
});
