import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("ten candles at 72 degrees, and the hidden mirrors", async ({ page }) => {
  await open(page, "/read/dev.grp.reflections.simple-roots.ten-candles");
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "72°", exact: true }).click();
  await plate.getByRole("button", { name: "Until nothing new appears" }).click();
  await expect(plate).toContainText("10 candles");
  await plate.getByRole("button", { name: "Show all mirrors" }).click();
  await expect(plate.locator(".kaleido__hidden")).toHaveCount(5);
});

test("a walk is folded, and home is reached", async ({ page }) => {
  await open(page, "/read/dev.grp.reflections.length.forty-five-exchanges");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("7 letters. 3 mirrors separate");
  const fold = plate.getByRole("button", { name: "Fold" });
  await fold.click();
  await expect(plate).toContainText("5 letters");
  await fold.click();
  await expect(plate).toContainText("No shorter walk ends here");
  await expect(fold).toBeDisabled();
});

test("one move on the first list", async ({ page }) => {
  await open(page, "/read/dev.grp.reflections.matsumoto.two-lists");
  const plate = page.locator(".plate").first();
  await plate.getByRole("group", { name: "The moves that are possible now" }).getByRole("button").first().click();
  await expect(plate).toContainText("1 move so far");
});

test("three orders on the sphere and in the disc", async ({ page }) => {
  await open(page, "/read/dev.grp.reflections.tits-cone.two-three-seven");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("48 rooms fill the sphere");
  await plate.getByRole("button", { name: "2, 3, 7" }).click();
  await expect(plate).toContainText("hyperbolic plane");
});

test("the game returns after six steps", async ({ page }) => {
  await open(page, "/read/dev.grp.root-systems.rank-two.whole-number-game");
  const plate = page.locator(".plate").first();
  for (let k = 0; k < 6; k++) await plate.getByRole("button", { name: /^Replace/ }).click();
  await expect(plate).toContainText("After 6 steps the pair is back");
});

test("the product of the three walls has order six for the cube", async ({ page }) => {
  await open(page, "/read/dev.grp.root-systems.longest.inside-out");
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "The product of all three walls" }).click();
  for (let k = 0; k < 6; k++) await plate.getByRole("button", { name: "Once more" }).click();
  await expect(plate).toContainText("After 6 times the room is back");
});

test("two strands that cross twice are pulled apart", async ({ page }) => {
  await open(page, "/atom/grp.reflections.length");
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "Pull apart" }).click();
  await expect(plate).toContainText("4 crossings");
});

test("one beginning comes back, the other does not", async ({ page }) => {
  await open(page, "/read/dev.grp.root-systems.rank-two.whole-number-game");
  const plate = page.locator(".plate").first();
  const p = plate.getByLabel("p", { exact: true });
  await p.focus();
  await page.keyboard.press("ArrowLeft");
  for (let k = 0; k < 4; k++) await plate.getByRole("button", { name: /^Replace/ }).click();
  await expect(plate).toContainText("From (1, 0) the game is back after 4 steps");
  await plate.getByRole("button", { name: "(0, 1)" }).click();
  await plate.getByRole("button", { name: /^Replace/ }).click();
  await expect(plate).not.toContainText("the game is back");
});
