import { expect, test } from "@playwright/test";
import { open } from "./plates";

const read = (id: string) => `/read/dev.prob.independence.${id}`;

test("a host is two numbers", async ({ page }) => {
  await open(page, read("conditioning.two-hosts"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Better change.");
  await plate.getByRole("button", { name: "today's host" }).click();
  await expect(plate).toContainText("Stay or change, it is all the same.");
  await expect(plate).toContainText("you would have seen the prize");
});

test("two events on a die", async ({ page }) => {
  await open(page, read("product.sum-seven"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Not independent.");
  await expect(plate).toContainText("20 of them are independent of your A");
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
  await expect(plate).toContainText("Your smallest so far is");
  await plate.getByRole("button", { name: "X + Y" }).click();
  await expect(plate).toContainText("No move can change it.");
});

test("two sheets of noise and the picture between them", async ({ page }) => {
  await open(page, read("room.the-lamp"));
  const plate = page.locator(".plate").first();
  const sheet = (n: number) => plate.locator(".pi-sheets path").nth(n).getAttribute("d");
  const [one, two, both] = [await sheet(0), await sheet(1), await sheet(2)];
  await plate.getByRole("group", { name: /Where the two sheets agree/ }).press("Space");
  expect(await sheet(0)).toBe(one);
  expect(await sheet(1)).not.toBe(two);
  expect(await sheet(2)).not.toBe(both);
});

test("three questions in pairs and all together", async ({ page }) => {
  await open(page, read("room.the-lamp"));
  const plate = page.locator(".plate").nth(1);
  await expect(plate).toContainText("yes, yes and yes never comes");
  await plate.getByRole("button", { name: "coins 1 2", exact: true }).click();
  await plate.getByRole("button", { name: "coins 3", exact: true }).click();
  await expect(plate).toContainText("Independent, all together.");
});

test("a place for the 3 that fits up to 10 is too wide later", async ({ page }) => {
  await open(page, read("zeta.small-numbers-first"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("9 is more likely than 8.");
  const three = plate.getByRole("slider", { name: "The chance of 3" });
  for (let i = 0; i < 80; i++) await three.press("ArrowLeft");
  await expect(plate).toContainText("Small numbers come first.");
  for (let i = 0; i < 15; i++) await three.press("ArrowLeft");
  await plate.getByRole("button", { name: "up to 1 000", exact: true }).click();
  await expect(plate).toContainText("is more likely than");
});

test("no rule moves the average", async ({ page }) => {
  await open(page, read("stopped-sum.first-girl"));
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "Go home after T, with −1" }).click();
  await expect(plate).toContainText("The average win is 0.");
  await expect(plate).toContainText("after 1 tosses on average");
});
