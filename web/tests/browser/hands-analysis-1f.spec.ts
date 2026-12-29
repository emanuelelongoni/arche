import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const plate = (page: Page, slider: string) => page.locator(".plate", { has: page.getByRole("slider", { name: slider, exact: true }) });
const pull = async (at: ReturnType<typeof plate>, name: string, key: string, times = 1) => {
  await at.getByRole("slider", { name, exact: true }).focus();
  for (let i = 0; i < times; i++) await at.page().keyboard.press(key);
};

test("over the edge: the best pile of four, and the border at s = 1", async ({ page }) => {
  await open(page, "/read/dev.ana.series.blocks.over-the-edge");
  const pile = plate(page, "The top book");
  await expect(pile).toContainText("not the best pile yet");
  await pull(pile, "The top book", "ArrowRight", 4);
  await pull(pile, "The second book", "ArrowRight", 1);
  await pull(pile, "The third book", "ArrowRight", 2);
  await pull(pile, "The lowest book", "ArrowRight", 2);
  await expect(pile).toContainText("no part of it is above the table");
  await expect(pile).toContainText("No other pile of four, always one book on another, reaches so far.");
  await pull(pile, "The lowest book", "ArrowRight");
  await expect(pile).toContainText("The upper four books are not in balance.");
  const blocks = plate(page, "The exponent s, in tenths");
  await expect(blocks).toContainText("The sum has a value");
  await pull(blocks, "The exponent s, in tenths", "ArrowLeft", 2);
  await expect(blocks).toContainText("The sum passes every bound.");
});

test("the generous bank: equal dates, and a fraction for e", async ({ page }) => {
  await open(page, "/read/dev.ana.series.e.the-generous-bank");
  const dates = plate(page, "Date 1");
  await pull(dates, "Date 3", "ArrowLeft", 15);
  await pull(dates, "Date 2", "ArrowRight", 20);
  await pull(dates, "Date 1", "ArrowRight", 15);
  await expect(dates).toContainText("2.4414 coins");
  await expect(dates).toContainText("the most that four payments can bring");
  for (const [i, times] of [[1, 1], [2, 1], [3, 1]]) await pull(dates, `Date ${i}`, "ArrowLeft", times);
  await expect(dates).toContainText("No single step of a hundredth gains anything now");
  const guess = plate(page, "The numerator p");
  await expect(guess).toContainText("so 19/7 is not e");
  await pull(guess, "The denominator q", "ArrowLeft", 6);
  await expect(guess).toContainText("Yours is the right one of the two.");
});

test("the head start: it stays, it melts, one steers, one multiplies", async ({ page }) => {
  await open(page, "/read/dev.ana.series.rearrangement.the-head-start");
  const start = plate(page, "The number of rounds");
  await pull(start, "The number of rounds", "ArrowRight", 30);
  await expect(start).toContainText("Together they are worth about 0.3466.");
  await start.getByRole("button", { name: "1/16" }).click();
  await expect(start).toContainText("the head start melts away");
  const steer = plate(page, "The amount in the end");
  await expect(steer).toContainText("8 in, 1 out");
  await pull(steer, "The amount in the end", "ArrowDown", 25);
  await expect(steer).toContainText("gives back first");
  const table = plate(page, "The last number n");
  await expect(table).toContainText("The dark cells are worth about 0.1260.");
  await table.getByRole("button", { name: "neither absolutely" }).click();
  await expect(table).toContainText("the triangle never does");
});

test("fading weights: the border, and a rhythm of one's own", async ({ page }) => {
  await open(page, "/read/dev.ana.series.abel.fading-weights");
  const border = plate(page, "The point z");
  await expect(border).toContainText("It has a value, but not absolutely.");
  await pull(border, "The point z", "ArrowUp");
  await expect(border).toContainText("the terms grow beyond every bound");
  await pull(border, "The point z", "ArrowDown", 2);
  await expect(border).toContainText("It converges absolutely.");
  const lamp = plate(page, "The number x, in hundredths");
  await expect(lamp).toContainText("Of all the weight, about 0.422 is dark.");
  await lamp.getByRole("button", { name: "Step 2 of the rhythm" }).click();
  await expect(lamp).toContainText("it is 0.600");
});

test("a pack of cards: the place c, the number C, too many corrections", async ({ page }) => {
  await open(page, "/read/dev.ana.series.stirling.pack-of-cards");
  const half = plate(page, "The place c");
  await pull(half, "The place c", "ArrowRight", 20);
  await expect(half).toContainText("Exactly right.");
  await half.getByRole("button", { name: "bent upwards" }).click();
  await expect(half).toContainText("0.167 too much");
  const caught = plate(page, "Which factorial");
  await pull(caught, "Which factorial", "ArrowRight", 12);
  await expect(caught).toContainText("So C lies between 2.50652 and 2.50684.");
  const many = plate(page, "The number of corrections");
  await pull(many, "The number of corrections", "ArrowRight", 5);
  await expect(many).toContainText("Stop here.");
  await pull(many, "The number of corrections", "ArrowRight");
  await expect(many).toContainText("Too many.");
});
