import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const at = async (page: Page, id: string) => {
  await open(page, `/read/dev.grp.nilpotent.${id}`);
  return page.locator(".plate").first();
};

test("eight lamps go dark and six do not", async ({ page }) => {
  const plate = await at(page, "two-series.eight-lamps");
  await plate.getByRole("button", { name: "Eight ticks" }).click();
  await expect(plate).toContainText("All lamps are dark.");
  await plate.getByRole("group", { name: "The number of lamps" }).getByRole("button", { name: "6" }).click();
  await plate.getByRole("button", { name: "Eight ticks" }).click();
  await expect(plate).toContainText("2 lamps are on.");
});

test("a changed entry changes the commutators", async ({ page }) => {
  const plate = await at(page, "depths.first-diagonal");
  const corner = plate.getByRole("table", { name: "[[a, b], c]", exact: true }).getByRole("cell").nth(3);
  await expect(corner).toHaveText("1");
  await plate.getByRole("button", { name: "c, row 3, column 4" }).click();
  await expect(corner).toHaveText("2");
});

test("orders multiply in one group and not in another", async ({ page }) => {
  const plate = await at(page, "finite.orders-that-multiply");
  await expect(plate).toContainText("Everywhere the orders multiply.");
  await plate.getByRole("button", { name: "S₃", exact: true }).click();
  await expect(plate).toContainText("In 6 coloured places");
});

test("the chance to generate is the same for larger polygons", async ({ page }) => {
  const plate = await at(page, "frattini.three-eighths");
  await expect(plate).toContainText("24 of 64 pairs");
  await plate.getByRole("button", { name: "16 corners" }).click();
  await expect(plate).toContainText("384 of 1024 pairs");
});

test("the symmetric group moves four elements in six ways", async ({ page }) => {
  const plate = await at(page, "fitting.four-elements");
  await expect(plate).toContainText("There are 6 ways, and 4 elements for each.");
  await plate.getByRole("button", { name: "A₅" }).click();
  await expect(plate).toContainText("There is one way, and 60 elements for each.");
});

test("the machine goes on for ever for a reflection and a turn", async ({ page }) => {
  const plate = await at(page, "test.two-elements");
  await expect(plate).toContainText("It stops after 1 round.");
  await plate.getByRole("group", { name: "The element x" }).getByRole("button", { name: "s", exact: true }).click();
  await expect(plate).toContainText("this goes on for ever");
});

test("four factors give one in the corner", async ({ page }) => {
  const plate = await at(page, "heisenberg.ten-thousand");
  for (const name of ["x", "y", "x inverse", "y inverse"]) await plate.getByRole("button", { name, exact: true }).click();
  await expect(plate).toContainText("4 factors, and 1 in the corner. The walk has come back.");
});

test("shares of commuting pairs", async ({ page }) => {
  const plate = await at(page, "commuting.more-than-half");
  await plate.getByRole("button", { name: "The 32 triples" }).click();
  await expect(plate).toContainText("544 of 1024 pairs");
});

test("a string is back after a few runs", async ({ page }) => {
  const plate = await at(page, "chains.eight-runs");
  for (let i = 0; i < 2; i++) await plate.getByRole("button", { name: "Run once" }).click();
  await expect(plate).toContainText("Back after 2 runs.");
});
