import { expect, test, type Locator, type Page } from "@playwright/test";
import { open } from "./plates";

const press = async (page: Page, at: Locator, key: string, n: number) => {
  await at.focus();
  for (let i = 0; i < n; i++) await page.keyboard.press(key);
};

test("the cosine finds its resting point, and its double does not", async ({ page }) => {
  await open(page, "/read/dev.top.fixed.multiplier.cosine-key");
  const plate = page.locator(".plate").first();
  for (let i = 0; i < 5; i++) await plate.getByRole("button", { name: "Take ten" }).click();
  await expect(plate).toContainText("After 53 steps: about 0.7391");
  await press(page, plate.getByRole("slider", { name: "The factor before the cosine" }), "ArrowRight", 100);
  await expect(plate).toContainText("The number that stays put is about 1.0299. The slope there is about −1.714.");
  await expect(plate).toContainText("each step makes an error that is not 0 larger in size");
});

test("a runner just behind the gate goes far before coming home", async ({ page }) => {
  await open(page, "/read/dev.top.fixed.line-attracts.two-runners");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("for good after 19 steps");
  await plate.getByRole("button", { name: "Take five" }).click();
  await expect(plate).toContainText("After 5 steps: about 0.073");
});

test("enough weight puts the image into the box", async ({ page }) => {
  await open(page, "/read/dev.top.fixed.eigenvalues.beyond-a-million");
  const plate = page.locator(".plate").first();
  const weight = plate.getByRole("slider", { name: "The weight of the second coordinate" });
  await press(page, weight, "ArrowRight", 2);
  await expect(plate).toContainText("The image just touches the edge");
  await press(page, weight, "ArrowRight", 1);
  await expect(plate).toContainText("The image lies inside the box.");
});

test("trace and determinant name the face", async ({ page }) => {
  await open(page, "/read/dev.top.fixed.equilibrium.standing-pendulum");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("A focus, coming in");
  await press(page, plate.getByRole("slider", { name: "The trace" }), "ArrowRight", 5);
  await expect(plate).toContainText("A centre");
  await press(page, plate.getByRole("slider", { name: "The matrix on the map" }), "ArrowDown", 15);
  await expect(plate).toContainText("A saddle");
});

test("a multiple of the square absorbs the term, unless it keeps step", async ({ page }) => {
  await open(page, "/read/dev.top.hyperbolic-dynamics.hartman.four-is-two-squared");
  const plate = page.locator(".plate").first();
  await press(page, plate.getByRole("slider", { name: "The multiple of the square" }), "ArrowRight", 100);
  await expect(plate).toContainText("The curve goes to itself.");
  await press(page, plate.getByRole("slider", { name: "The second factor" }), "ArrowLeft", 3);
  await expect(plate).toContainText("The term keeps step.");
});

test("between up and down the decision comes later", async ({ page }) => {
  await open(page, "/read/dev.top.hyperbolic-dynamics.stable.who-comes-in");
  const plate = page.locator(".plate").first();
  await press(page, plate.getByRole("slider", { name: "The second coordinate" }), "ArrowLeft", 7);
  await expect(plate).toContainText("Thrown up.");
  await press(page, plate.getByRole("slider", { name: "A small change" }), "ArrowLeft", 20);
  await expect(plate).toContainText("Thrown down.");
});

test("the stretched distance comes near to a quarter of the square of pi", async ({ page }) => {
  await open(page, "/read/dev.ana.complex-dynamics.koenigs.where-is-the-circle");
  const plate = page.locator(".plate").first();
  await press(page, plate.getByRole("slider", { name: "The number of steps" }), "ArrowRight", 4);
  await expect(plate).toContainText("2.4654");
});
