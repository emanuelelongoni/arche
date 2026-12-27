import { expect, test, type Locator } from "@playwright/test";

import { open } from "./plates";

const press = (at: Locator, name: string) => at.getByRole("button", { name, exact: true }).click();
const turn = async (at: Locator, name: string, key: string, times: number) => {
  await at.getByRole("slider", { name, exact: true }).focus();
  for (let i = 0; i < times; i++) await at.page().keyboard.press(key);
};

test("the arm corrects itself, and says when it cannot", async ({ page }) => {
  await open(page, "/read/dev.ana.contract.inverse-function.arm-and-elbow");
  const plates = page.locator(".plate", { has: page.locator("svg.art") });
  const [correct, field] = [plates.nth(0), plates.nth(1)];
  // The numbers of the table in the text.
  await expect(correct).toContainText("at first: 56 mm");
  await expect(correct.locator(".big")).toHaveText("After 1 correction the hand is 5.3 mm off.");
  await press(correct, "Correct once more");
  await expect(correct.locator(".big")).toHaveText("After 2 corrections the hand is 0.68 mm off.");
  await press(correct, "stretched");
  await expect(correct).toContainText("The corrections cannot begin.");
  await turn(field, "The bend of the elbow", "ArrowLeft", 45);
  await expect(field).toContainText("Stretched: the determinant is 0.");
  await expect(field).toContainText("the elbow turns by 7.2°");
  await expect(field).toContainText("One millimetre farther out is impossible.");
});

test("a point on the map says for which unknown one can solve", async ({ page }) => {
  await open(page, "/read/dev.ana.contract.implicit-function.lines-that-cross");
  const plates = page.locator(".plate", { has: page.locator("svg.art") });
  const [line, roots] = [plates.nth(0), plates.nth(1)];
  await expect(line.locator(".big")).toContainText("y is a function of x");
  await press(line, "y³ − x");
  await expect(line.locator(".big")).toHaveText("Near your point x is a function of y.");
  await press(line, "y³ − x³");
  await expect(line).toContainText("The theorem says nothing.");
  await expect(roots.locator(".big")).toHaveText("Three real roots: −3.000, 1.000, 2.000.");
  await press(roots, "two that have met");
  await expect(roots).toContainText("At 1.000 the curve is level, so the theorem says nothing about this root.");
  await turn(roots, "The number c", "ArrowRight", 1);
  await expect(roots.locator(".big")).toContainText("One real root");
});

test("the path touches a contour line, and the fence has its price", async ({ page }) => {
  await open(page, "/read/dev.ana.contract.lagrange.price-of-a-fence");
  const plates = page.locator(".plate", { has: page.locator("svg.art") });
  const [path, garden] = [plates.nth(0), plates.nth(1)];
  await expect(path).toContainText("You cross the contour line");
  await press(path, "Go to a place where they touch");
  await expect(path).toContainText("This is the highest point of the path.");
  await press(path, "in a bow");
  await press(path, "Go to a place where they touch");
  await expect(path).toContainText("It is the lowest point nearby.");
  await expect(garden).toContainText("λ₁ = 2.0 and λ₂ = 0.0");
  await turn(garden, "How far the first fence is moved", "ArrowRight", 5);
  await expect(garden).toContainText("lets the least value go down by 0.75. The price has promised at most 2.0 · 0.5 = 1.00.");
  await press(garden, "on the fence");
  await expect(garden).toContainText("The price is 0, although the fence is touched.");
});

test("a line is turned, and a form is pulled from a pass to a pit", async ({ page }) => {
  await open(page, "/read/dev.ana.linearise.critical.every-direction-up");
  const plates = page.locator(".plate", { has: page.locator("svg.art") });
  const [line, form] = [plates.nth(0), plates.nth(1)];
  await press(line, "nearly level");
  await expect(line).toContainText("Your shortest stretch so far is 0.0350.");
  await press(line, "exactly level");
  await expect(line).toContainText("Here the ground goes up all the way.");
  await expect(form.locator(".big")).toHaveText("AC − B² = −12. A pass.");
  await turn(form, "The number B", "ArrowLeft", 2);
  await expect(form).toContainText("The test says nothing.");
  await turn(form, "The number B", "ArrowLeft", 1);
  await expect(form).toContainText("A pit.");
});

test("the wall becomes lower far out, and the well finds its place", async ({ page }) => {
  await open(page, "/read/dev.ana.optimisation.convex.road-and-land");
  const plates = page.locator(".plate", { has: page.locator("svg.art") });
  const [wall, well] = [plates.nth(0), plates.nth(1)];
  await expect(wall.locator(".big")).toHaveText("Here the wall has the height 1.448.");
  await press(wall, "y = 60");
  await expect(wall.locator(".big")).toHaveText("Here the wall has the height 1.018.");
  await press(well, "Show me the place");
  await expect(well).toContainText("the pipes meet at 120°, 120°, 120°.");
  await press(well, "a wide angle");
  await press(well, "Show me the place");
  await expect(well).toContainText("The best well is in the village p.");
});

test("whatever the reader does to the heights, the sum stays", async ({ page }) => {
  await open(page, "/read/dev.top.morse.heights.seven-summits");
  const plates = page.locator(".plate", { has: page.locator("svg.art") });
  await expect(plates).toHaveCount(5);
  const [ring, change, island, water, wheel] = [0, 1, 2, 3, 4].map((i) => plates.nth(i));
  await ring.getByRole("button", { name: "Neighbour 1, lower" }).click();
  // One ring in two parts of the text.
  await expect(change).toContainText("An even slope. It counts as no pass.");
  await press(island, "seven summits");
  await expect(island).toContainText("1 pit (the sea), 6 passes, 7 peaks.");
  for (let i = 0; i < 8; i++) {
    await press(island, i % 2 ? "Lower it" : "All heights anew");
    await expect(island.locator(".big")).toHaveText(/ = 2$/);
    await press(wheel, i % 2 ? "Raise it" : "All heights anew");
    await expect(wheel.locator(".big")).toHaveText(/ = 0$/);
  }
  await press(water, "The next corner");
  await expect(water).toContainText("The sea has come in.");
  await press(water, "To the top");
  await expect(water.locator(".big")).toHaveText("N = 2");
});
