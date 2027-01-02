import { expect, test, type Locator } from "@playwright/test";
import { open } from "./plates";

const SPAN = "/read/dev.lin.spaces.span.what-is-reached";
const build = async (game: Locator, lamps: number[]) => {
  for (const i of lamps) await game.getByRole("button", { name: `Join the new switch to lamp ${i}` }).click();
  await game.getByRole("button", { name: "Build" }).click();
};

test("the game: nothing new, a careful game that is lost, and its board further down", async ({ page }) => {
  await open(page, SPAN);
  const game = page.locator(".plate", { has: page.getByRole("button", { name: "Ben begins" }) });
  await build(game, []);
  await expect(game).toContainText("A switch without a lamp does nothing.");
  await build(game, [2]);
  await expect(game).toContainText("Ben built b");
  await build(game, [2]);
  await expect(game).toContainText("This would be nothing new.");
  // Two safe switches are there, so whatever is new loses. The choice has stayed, so this takes lamp 2 out and leaves lamp 1 alone.
  await build(game, [2, 1]);
  await expect(game).toContainText("You lose.");
  await expect(game).not.toContainText("Another switch would not have lost.");
  const even = page.locator(".plate", { hasText: "The board of your last game" });
  await expect(even).toContainText("without the switch that lost");
  // Lamp 2 has a switch of its own, so the marked lamps are 1, or 1 and 3.
  await even.getByRole("button", { name: "Mark lamp 1" }).click();
  const found = even.getByText("Every switch changes an even number of marked lamps.");
  if (!(await found.isVisible())) await even.getByRole("button", { name: "Mark lamp 3" }).click();
  await expect(found).toBeVisible();
});

test("the game: a mistake is named, and Ben can begin", async ({ page }) => {
  await open(page, SPAN);
  const game = page.locator(".plate", { has: page.getByRole("button", { name: "Ben begins" }) });
  await build(game, [1]);
  await expect(game).toContainText("You built a, and now a lights lamp 1 and no other. Another switch would not have lost.");
  await game.getByRole("button", { name: "3 lamps" }).click();
  await game.getByRole("button", { name: "Ben begins" }).click();
  await expect(game).toContainText("Ben built a");
});

test("the secret: known without asking, never a hunch, and then certain", async ({ page }) => {
  await open(page, SPAN);
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "Another secret" }) });
  const ask = async (circles: number[]) => {
    for (const i of circles) await plate.getByRole("button", { name: `Ask about circle ${i}` }).click();
    await plate.getByRole("button", { name: "Ask", exact: true }).click();
  };
  await ask([]);
  await expect(plate).toContainText("Ask about at least one circle.");
  await ask([1, 2]);
  await expect(plate).toContainText("4 of them contain circle 1, and 4 do not.");
  await ask([2, 3]);
  await ask([1, 3]);
  await expect(plate).toContainText("You know this already: odd.");
  await ask([1, 3, 1]);
  await expect(plate).toContainText("Now you know: circle 1 is not marked.");
  await plate.getByRole("button", { name: "Take the last question back" }).click();
  await expect(plate).toContainText("2 of them contain circle 1, and 2 do not.");
});
