import { expect, test } from "@playwright/test";
import { open } from "./plates";

const read = (id: string) => `/read/dev.top.${id}`;

test("contour lines that touch make a cliff", async ({ page }) => {
  await open(page, read("functions.normal-tests.contour-lines"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("The heights are known up to 1/4.");
  await plate.getByRole("slider", { name: "Where a new line lies in its gap" }).focus();
  for (let i = 0; i < 10; i++) await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("The lines touch. There is a cliff: at one point the height is 1, and just to its left it is 0.");
});

test("two functions that do not tell two points apart", async ({ page }) => {
  await open(page, read("metrisation.completely-regular.all-the-values"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Here the two values tell the point from 0 clearly.");
  const slider = plate.getByRole("slider", { name: "The point t" });
  await slider.focus();
  for (let i = 0; i < 50; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("The images are near, and the points are far from each other.");
  await plate.getByRole("button", { name: "cos ½t and sin ½t" }).click();
  await expect(plate).toContainText("it never gets there. The two values tell the point from 0 clearly.");
});

test("a digit adds its weight", async ({ page }) => {
  await open(page, read("functions.countable-distance.half-of-the-half"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("The first 10 places give about 0.124.");
  await plate.getByRole("button", { name: "Digit at place 1: 0" }).click();
  await expect(plate).toContainText("The first 10 places give about 0.624.");
  await plate.getByRole("button", { name: "1, 1, 1, …" }).click();
  await expect(plate).toContainText("For two lists that differ everywhere the sum is infinite, so these weights give no distance.");
});

test("more rounds make the error smaller", async ({ page }) => {
  await open(page, read("compact.tietze.two-thirds"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("≈ 0.66667.");
  await plate.getByRole("button", { name: "12 rounds" }).click();
  await expect(plate).toContainText("≈ 0.00771.");
});

test("weights that are cut off end before the border", async ({ page }) => {
  await open(page, read("functions.partition.hats"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("the weights 0.60, 0.40, 0.00");
  await plate.getByRole("button", { name: "first cut off" }).click();
  await expect(plate).toContainText("the weights 0.75, 0.25, 0.00");
});

test("a set touches a point that is not in it", async ({ page }) => {
  await open(page, read("functions.ring-knows-space.eight-solutions"));
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "all 1/n" }).click();
  await expect(plate).toContainText("The point x belongs to A.");
  await plate.getByRole("slider", { name: "The point x" }).focus();
  for (let i = 0; i < 20; i++) await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("The point x is not in A, but A touches it.");
});
