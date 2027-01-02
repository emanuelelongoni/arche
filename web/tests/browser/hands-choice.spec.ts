import { expect, test } from "@playwright/test";
import { open } from "./plates";

const read = (id: string) => `/read/dev.set.choice.${id}`;

test("the votes of four things always name one, and three things can go round in a circle", async ({ page }) => {
  await open(page, read("fair-rule.rock-paper-scissors"));
  const four = page.locator(".plate").first();
  await expect(four).toContainText("The rule takes A.");
  await four.getByRole("button", { name: "From A and D, A is taken. Turn round" }).press("Enter");
  await expect(four).toContainText("The votes are 2 + 2 + 1 + 1 = 6.");
  const three = page.locator(".plate").nth(1);
  await three.getByRole("button", { name: "From A and C, A is taken. Turn round" }).press("Enter");
  await expect(three).toContainText("Nobody is marked.");
  await three.getByRole("button", { name: "6 things" }).click();
  await three.getByRole("button", { name: "From A and C, A is taken. Turn round" }).press("Enter");
  await three.getByRole("button", { name: "From D and F, D is taken. Turn round" }).press("Enter");
  await expect(three).toContainText("there is no fair rule for 6 things.");
});

test("four people choose lists as alike as they can", async ({ page }) => {
  await open(page, read("dependent.town-without-dead-ends"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("8 different elements remain.");
  await plate.getByRole("button", { name: /^Person 1, element 1: c/ }).click();
  await expect(plate).toContainText("8 different elements remain.");
});

test("the page finds two sets with the same number", async ({ page }) => {
  await open(page, read("climb.four-numbers-at-most"));
  const plate = page.locator(".plate").first();
  const look = plate.getByRole("button", { name: "Look at one" });
  for (let i = 0; i < 4 && (await look.count()); i++) await look.click();
  await expect(plate).toContainText("and it lies only in the larger set.");
  await plate.getByRole("button", { name: /^Beside ∅ stands 2/ }).click();
  await expect(plate).toContainText("I have seen nothing yet.");
});

test("a climb goes on after infinitely many steps, and after infinitely many rows", async ({ page }) => {
  await open(page, read("climb.four-numbers-at-most"));
  const plate = page.locator(".plate").nth(1);
  const press = (name: string) => plate.getByRole("button", { name, exact: true }).click();
  await expect(plate).toContainText("The rule names 6.");
  await press("Infinitely many steps");
  await expect(plate).toContainText("The rule names 1.");
  await press("Infinitely many steps");
  await expect(plate).toContainText("It is there already. So the climb is over.");
  await press("first the odd ones, then their doubles");
  await press("Infinitely many steps");
  await expect(plate).toContainText("The rule names 2.");
  await press("Infinitely many rows");
  await expect(plate).toContainText("The rule names 0.");
  await press("One step");
  await expect(plate).toContainText("It is there already. So the climb is over.");
});

test("five things are put into one line", async ({ page }) => {
  await open(page, read("one-function.two-heaps"));
  const plate = page.locator(".plate").first();
  const pairs = plate.locator(".inline__pairs button");
  for (let i = 0; i < 7 && (await pairs.count()); i++) await pairs.first().click();
  await expect(plate).toContainText("All five stand in one line.");
  await plate.getByRole("button", { name: "Begin again" }).click();
  await expect(plate).toContainText("7 pairs are not yet compared.");
});

test("lines are taken away until each town has chosen a station", async ({ page }) => {
  await open(page, read("spanning-tree.railway"));
  const plate = page.locator(".plate").first();
  for (const [town, n] of [["A", 3], ["B", 2], ["C", 4]] as const)
    for (let i = 2; i <= n; i++) await plate.getByRole("button", { name: `The line from station ${i} of town ${town} to the capital` }).press("Enter");
  await expect(plate).toContainText("No round trip, and every place can be reached.");
  await expect(plate).toContainText("12 lines are left.");
});

test("with finer steps the other set comes first", async ({ page }) => {
  await open(page, read("socks-of-numbers.which-is-the-left-sock"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("With whole steps the set of √2 comes first.");
  await plate.getByRole("slider", { name: "The number n" }).press("ArrowRight");
  await expect(plate).toContainText("the set of −√2 comes first.");
  await expect(plate).toContainText("Its first number stands about 0.172 of a step after 0.");
});

test("the forecaster learns from an error", async ({ page }) => {
  await open(page, read("prediction.lamp-without-a-law"));
  const plate = page.locator(".plate").first();
  const moment = plate.getByRole("slider", { name: "The moment" });
  for (let i = 0; i < 3; i++) await moment.press("ArrowLeft");
  await expect(plate).toContainText("The forecast is off. That is wrong.");
  await plate.getByRole("button", { name: "Moment 2: on. Change it" }).click();
  await expect(plate).toContainText("That is right.");
  await plate.getByRole("button", { name: "the enemy" }).click();
  await expect(plate).toContainText("That is wrong.");
  await expect(plate.locator(".lamps__told")).toHaveCount(3);
});
