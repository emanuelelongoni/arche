import { expect, test } from "@playwright/test";
import { open } from "./plates";

const read = (id: string) => `/read/dev.prob.independence.${id}`;

test("a host is two numbers", async ({ page }) => {
  await open(page, read("conditioning.two-hosts"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Better change.");
  await plate.getByRole("button", { name: "today's host" }).click();
  await expect(plate).toContainText("Stay or change, it is all the same.");
});

test("two events on a die", async ({ page }) => {
  await open(page, read("product.sum-seven"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Not independent.");
  for (const n of [1, 2, 6]) await plate.getByRole("button", { name: `${n} in B` }).click();
  await plate.getByRole("button", { name: "3 in B" }).click();
  await plate.getByRole("button", { name: "3 in B" }).click();
  await expect(plate).toContainText("Independent!");
});

test("a grain goes round four corners", async ({ page }) => {
  await open(page, read("only-sums.ten-million-hats"));
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "X · Y" }).click();
  await plate.getByRole("button", { name: "X = 1, Y = 1: 2 grains" }).click();
  await expect(plate.getByRole("button", { name: "X = 1, Y = 2: 2 grains" })).toBeDisabled();
  await plate.getByRole("button", { name: "X = 2, Y = 2: 2 grains" }).click();
  await expect(plate).toContainText("It has noticed the moves.");
  await plate.getByRole("button", { name: "X + Y" }).click();
  await expect(plate).toContainText("No move can change it.");
});

test("three questions in pairs and all together", async ({ page }) => {
  await open(page, read("room.the-lamp"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("yes, yes and yes never comes");
  await plate.getByRole("button", { name: "coins 1 2", exact: true }).click();
  await plate.getByRole("button", { name: "coins 3", exact: true }).click();
  await expect(plate).toContainText("Independent, all together.");
});

test("a list has steps, and the other draw has none", async ({ page }) => {
  await open(page, read("zeta.small-numbers-first"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("There is a step.");
  await plate.getByRole("button", { name: "all numbers" }).click();
  await expect(plate).toContainText("The line runs through, always.");
});

test("no rule moves the average", async ({ page }) => {
  await open(page, read("stopped-sum.first-girl"));
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "Go home after T, with −1" }).click();
  await expect(plate).toContainText("The average win is 0.");
  await expect(plate).toContainText("after 1 tosses on average");
});
