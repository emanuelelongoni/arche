import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("more steps help until the rounding is felt", async ({ page }) => {
  await open(page, "/read/dev.ana.steps.order.two-and-a-half");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "Digits of the calculator" }) });
  await expect(plate).toContainText("This is the order 1 at work.");
  await plate.getByRole("button", { name: "Four questions" }).click();
  await plate.getByRole("slider", { name: "Number of steps, as a power of two" }).focus();
  for (let i = 0; i < 10; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("Further to the right this picture does not go.");
});

test("the reader's own rule is quiet or explodes", async ({ page }) => {
  await open(page, "/read/dev.ana.steps.memory.minus-five");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "The number alpha" }) });
  await expect(plate).toContainText("The echo explodes.");
  await plate.getByRole("button", { name: "The plain rule" }).click();
  await expect(plate).toContainText("The echo stays bounded.");
  await plate.getByRole("button", { name: "The sharp rule" }).click();
  await expect(plate).toContainText("that is, not at all");
});

test("the swing in whole numbers comes back, and the robot does not", async ({ page }) => {
  await open(page, "/read/dev.ana.steps.kept.two-planets");
  await expect(page.locator(".plate", { has: page.getByRole("slider", { name: "The start" }) })).toContainText("Back at the start after 78 steps.");
  await open(page, "/read/dev.ana.steps.turns.into-the-gap");
  const robot = page.locator(".plate", { has: page.getByRole("button", { name: "turn left" }) });
  await expect(robot).toContainText("0.339 to the right, 0.105 ahead.");
  await robot.getByRole("button", { name: "Taken back properly" }).click();
  await expect(robot).toContainText("Everything is taken back.");
});

test("the reader's two lines go on through the text", async ({ page }) => {
  await open(page, "/read/dev.lin.numeric.repetition.two-people");
  const lines = page.locator(".plate", { has: page.getByRole("button", { name: "Let them exchange the unknowns" }) });
  await expect(lines).toContainText("each round leaves about 8.3% of the error.");
  await page.getByRole("button", { name: "Next round" }).click();
  await expect(page.locator(".plate", { has: page.getByRole("button", { name: "Next round" }) })).toContainText("Whatever you did to it before is on its way out.");
});

test("the second thermometer begins where the text is, with ten steps of the trapezium rule", async ({ page }) => {
  await open(page, "/read/dev.ana.steps.stiff.hasty-thermometer");
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "Trapezium" }) });
  await expect(plate).toContainText("the error is about 0.67.");
  await plate.getByRole("button", { name: "Implicit" }).click();
  await expect(plate).toContainText("It stays on its side and becomes smaller.");
});

test("two lines that are one have more than one solution", async ({ page }) => {
  await open(page, "/read/dev.lin.numeric.repetition.two-people");
  const lines = page.locator(".plate", { has: page.getByRole("button", { name: "Let them exchange the unknowns" }) });
  await lines.getByRole("button", { name: "Nearly parallel" }).click();
  await lines.getByRole("slider", { name: "Turn Hugo's line" }).focus();
  for (let i = 0; i < 4; i++) await page.keyboard.press("ArrowLeft");
  await expect(lines).toContainText("Every point of it is a solution.");
  await expect(page.locator(".plate", { has: page.getByRole("button", { name: "Next round" }) })).toContainText("The two lines are one");
});

test("with other lines the history of the point begins again", async ({ page }) => {
  await open(page, "/read/dev.lin.numeric.repetition.two-people");
  const lines = page.locator(".plate", { has: page.getByRole("button", { name: "Let them exchange the unknowns" }) });
  const rounds = page.locator(".plate", { has: page.getByRole("button", { name: "Next round" }) });
  for (let i = 0; i < 3; i++) await rounds.getByRole("button", { name: "Next round" }).click();
  await expect(rounds.locator(".bar")).toHaveCount(4);
  await lines.getByRole("button", { name: "At right angles" }).click();
  await expect(rounds.locator(".bar")).toHaveCount(1);
  await rounds.getByRole("button", { name: "Next round" }).click();
  await expect(rounds.locator(".bar")).toHaveCount(2);
});
