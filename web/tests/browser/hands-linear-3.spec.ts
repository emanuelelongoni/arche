import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("a knife finds a circle, and a row that goes leaves numbers between the old ones", async ({ page }) => {
  await open(page, "/read/dev.lin.perturb.extremal.one-cut-two-numbers");
  const [knife, away] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await knife.getByRole("button", { name: "a circle" }).click();
  await expect(knife).toContainText("A circle with the radius 2");
  await expect(away).toContainText("Each new one lies strictly between two old ones.");
  await away.getByRole("button", { name: "one number twice" }).click();
  await expect(away).toContainText("The number 2 is there twice in the whole, so it must be there in the part.");
});

test("two matrices are turned, a corner is pushed, and an eigenvector turns", async ({ page }) => {
  await open(page, "/read/dev.lin.perturb.sum.no-further-than-the-push");
  const [turn, corner, pass] = [0, 1, 2].map((i) => page.locator(".plate").nth(i));
  await turn.getByRole("button", { name: "by 90°" }).click();
  await expect(turn).toContainText("A + B has the eigenvalues 2 and 2.");
  await corner.getByRole("slider", { name: "Number of rows" }).focus();
  await page.keyboard.press("ArrowLeft");
  await expect(corner).toContainText("All 15 eigenvalues were 0.");
  await pass.getByRole("slider", { name: "The parameter t" }).focus();
  for (let i = 0; i < 12; i++) await page.keyboard.press("ArrowRight");
  await expect(pass).toContainText("The larger one has an eigenvector at 45°");
  await expect(pass).toContainText("the directions turn fastest");
});

test("a diagonal is reached by transfers or excluded", async ({ page }) => {
  await open(page, "/read/dev.lin.perturb.diagonal.six-corners");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("One transfer leads there: 6, 2, 1 → 5, 3, 1");
  await plate.getByRole("button", { name: "all equal" }).click();
  await expect(plate).toContainText("Two transfers lead there");
  await plate.getByRole("button", { name: "one entry too large" }).click();
  await expect(plate).toContainText("Not possible. The largest entry is 7, but the largest eigenvalue is only 6.");
});

test("discs exclude the number 0, and one of them contains no eigenvalue", async ({ page }) => {
  await open(page, "/read/dev.lin.perturb.discs.where-to-look");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("The point 0 lies in no disc, so the matrix is invertible.");
  await plate.getByRole("button", { name: "an empty disc" }).click();
  await expect(plate).toContainText("The disc of row 1 contains no eigenvalue.");
  await plate.getByRole("slider", { name: "Unit of coordinate 2" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("The radii are 2, 2 and 0.");
  await expect(plate).not.toContainText("contains no eigenvalue");
  await plate.getByRole("button", { name: "symmetric" }).click();
  await expect(plate).toContainText("has 3 separate parts. They hold 1, 1, 1 eigenvalues.");
});

test("four numbers change and the eigenvectors stay, and a vector falls into its parts", async ({ page }) => {
  await open(page, "/read/dev.lin.several.shared.four-numbers-of-yours");
  const [four, split] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await expect(four).toContainText("−7 times (1, −1, 1, −1)");
  await four.getByRole("button", { name: "(1, 1, 1, 1)" }).click();
  await expect(four).toContainText("9 times (1, 1, 1, 1)");
  await split.getByRole("button", { name: "one place" }).click();
  await expect(split).toContainText("All four parts are not 0");
});

test("the block in the corner gives five matrices that commute", async ({ page }) => {
  await open(page, "/read/dev.lin.several.size.five-of-size-four");
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "Row 2, column 4" }).click();
  await expect(plate).toContainText("Not all of them commute");
  await plate.getByRole("button", { name: "Row 1, column 2" }).click();
  for (const name of ["Row 1, column 4", "Row 2, column 3"]) await plate.getByRole("button", { name }).click();
  await expect(plate).toContainText("5 independent matrices, all commute");
  await expect(plate).toContainText("there is no larger family");
});

test("weights prove that there is no solution, and a line that there is no sum", async ({ page }) => {
  await open(page, "/read/dev.lin.inequalities.none.zero-below-minus-two");
  const [add, decide, cone] = [0, 1, 2].map((i) => page.locator(".plate").nth(i));
  await add.getByRole("slider", { name: "Weight of inequality 3" }).focus();
  for (let i = 0; i < 3; i++) await page.keyboard.press("ArrowRight");
  await expect(add).toContainText("This is false. So the three conditions have no common solution.");
  await expect(decide).toContainText("is a common solution");
  await expect(cone).toContainText("So b lies outside the cone.");
  await cone.getByRole("slider", { name: "The vector b" }).focus();
  for (let i = 0; i < 2; i++) await page.keyboard.press("ArrowRight");
  await expect(cone).toContainText("No factor is negative, so b lies in the cone.");
});

test("a plan and prices are led to each other until they meet", async ({ page }) => {
  await open(page, "/read/dev.lin.inequalities.best.two-offers");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("8 ≤ best value ≤ 24");
  await plate.getByRole("slider", { name: "The plan" }).focus();
  for (let i = 0; i < 4; i++) await page.keyboard.press("ArrowRight");
  await plate.getByRole("slider", { name: "The prices" }).focus();
  for (let i = 0; i < 2; i++) await page.keyboard.press("ArrowLeft");
  for (let i = 0; i < 2; i++) await page.keyboard.press("ArrowDown");
  await expect(plate).toContainText("They meet at 14. Both are the best.");
});

test("both sides of a game move until they hold the same number", async ({ page }) => {
  await open(page, "/read/dev.lin.inequalities.game.left-or-right");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Move the two points until the dashed lines are at the same height.");
  for (const name of ["How often the guesser says left", "How often the coin is hidden left"]) {
    await plate.getByRole("slider", { name }).focus();
    for (let i = 0; i < 2; i++) await page.keyboard.press("ArrowLeft");
  }
  await expect(plate).toContainText("They meet: the game is worth");
  await plate.getByRole("button", { name: "one guess is always better" }).click();
  await expect(plate).toContainText("In this game chance is not needed.");
});

test("a point of the sphere has its shadow among the values", async ({ page }) => {
  await open(page, "/read/dev.lin.perturb.range.shadow-of-a-sphere");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("The value is 0.60.");
  await plate.getByRole("button", { name: "to the back of the sphere" }).click();
  await expect(plate.getByRole("button", { name: "to the front of the sphere" })).toBeVisible();
  await plate.getByRole("button", { name: "a normal matrix" }).click();
  await expect(plate).toContainText("The shadow is only the segment between the two eigenvalues.");
});
