import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("primes are multiplied, and a line between two of them gives a second group", async ({ page }) => {
  await open(page, "/read/dev.grp.classification.cyclic-orders.only-one-group");
  const plate = page.locator(".plate", { has: page.locator(".primes") });
  await expect(plate).toContainText("n = 385: more than one group.");
  for (let i = 0; i < 2; i++) await plate.getByRole("button", { name: /^11,/ }).click();
  await expect(plate).toContainText("n = 35: only one group.");
  await plate.getByRole("button", { name: /^5,/ }).click();
  await expect(plate).toContainText("The square of 5 divides n.");
});

test("two groups are compared, and an order is pressed in the sieve", async ({ page }) => {
  await open(page, "/read/dev.grp.classification.order-statistics.counting-orders");
  const plate = page.locator(".plate", { has: page.locator(".chips") });
  await expect(plate.locator(".big")).toHaveText("Each order occurs equally often.");
  await plate.getByRole("button", { name: "8", exact: true }).click();
  await expect(plate.locator(".big")).toHaveText("The numbers for the orders differ.");
  await open(page, "/read/dev.grp.classification.simple-up-to-200.which-resist");
  const sieve = page.locator(".plate", { has: page.locator(".sieve") });
  const box = (await sieve.locator(".sieve").boundingBox())!;
  await sieve.locator(".sieve").click({ position: { x: (box.width * 19.5) / 20, y: (box.height * 2.5) / 10 } });
  await expect(sieve).toContainText("60 = 22 · 3 · 5: no test says no.");
  await sieve.getByRole("slider", { name: "The order" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(sieve).toContainText("61: test 1 says no.");
});

test("the element outside: a rule that cannot be is explained", async ({ page }) => {
  await open(page, "/read/dev.grp.classification.up-to-fifteen.twenty-eight-groups");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "The square of b" }) });
  await expect(plate.locator(".big")).toHaveText("This is Dic₃.");
  await plate.getByRole("slider", { name: "The square of b" }).focus();
  await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("There is no such group.");
});

test("a die is changed and the sums change with it", async ({ page }) => {
  await open(page, "/read/dev.comb.genfun.operations.series-multiply");
  const plate = page.locator(".plate").first();
  await expect(plate.locator(".big")).toHaveText("The sum 3 gives them away.");
  await plate.getByRole("button", { name: "the strange ones" }).click();
  await expect(plate).toContainText("X2 + 2X3 + 3X4");
});
