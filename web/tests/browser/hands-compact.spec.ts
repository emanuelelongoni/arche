import { expect, test } from "@playwright/test";
import { open } from "./plates";

const read = (id: string) => `/read/dev.top.${id}`;

test("with the set of 0 there is one margin for all points, without it there is none", async ({ page }) => {
  await open(page, read("finite.induction.one-margin-for-all"));
  const plate = page.locator(".plate").first();
  const before = await plate.locator(".duo__say").innerText();
  await plate.getByRole("group", { name: "The covering" }).getByRole("button").nth(1).click();
  await expect(plate.locator(".duo__say")).not.toHaveText(before);
});

test("a bound for the unknown closes the shadow", async ({ page }) => {
  await open(page, read("tube.projection.light-from-above"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("The shadow is closed. The solutions cannot leave the strip.");
  await plate.getByRole("button", { name: "all numbers" }).click();
  await expect(plate).toContainText("The shadow is not closed.");
});

test("the edges of a box: how many are enough", async ({ page }) => {
  await open(page, read("compact.three-forms.one-more-axis"));
  const plate = page.locator(".plate").first();
  const before = await plate.locator(".duo__say").innerText();
  await plate.getByRole("slider", { name: "The cut" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(plate.locator(".duo__say")).not.toHaveText(before);
});

test("strips cover a square only if they cover a side", async ({ page }) => {
  await open(page, read("compact.tychonoff.shoes-and-socks"));
  const plate = page.locator(".plate").first();
  const before = await plate.locator(".duo__say").innerText();
  await plate.getByRole("group", { name: "Four strips to begin with" }).getByRole("button").nth(1).click();
  await expect(plate.locator(".duo__say")).not.toHaveText(before);
});

test("with three colours one pair is always left, and a point can be coloured", async ({ page }) => {
  await open(page, read("finite.plane-colouring.seven-points"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("One pair at distance 1 with the same colour.");
  await plate.getByRole("button", { name: "four colours" }).click();
  await plate.getByRole("button", { name: /^D′,/ }).focus();
  for (let i = 0; i < 3 && (await plate.innerText()).includes("One pair"); i++) await page.keyboard.press("Enter");
  await expect(plate).not.toContainText("One pair at distance 1");
});

test("the second solution becomes the new point", async ({ page }) => {
  await open(page, read("finite.new-point.over-the-top"));
  const plate = page.locator(".plate").first();
  await plate.getByRole("slider", { name: "The number ε" }).focus();
  for (let i = 0; i < 12; i++) await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("ε = 0: x = 1, and the second solution is the new point.");
  await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("The second solution is on the left.");
});

test("each question splits the new points, unless late numbers agree", async ({ page }) => {
  await open(page, read("finite.standing-still.every-question-answered"));
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "Is it a multiple of 3?" }).click();
  await expect(plate).toContainText("4 new points are needed.");
  await plate.getByRole("button", { name: "Is it less than 20?" }).click();
  await expect(plate).toContainText("4 new points are needed.");
});

test("the time says the place", async ({ page }) => {
  await open(page, read("compact.peano-curve.yes-and-no"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("x = 0.000, y = 1.000");
  await plate.getByRole("slider", { name: "The time" }).focus();
  for (let i = 0; i < 9; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("x = 0.500, y = 1.000");
});
