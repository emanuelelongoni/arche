import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const plate = (page: Page, slider: string) => page.locator(".plate", { has: page.getByRole("slider", { name: slider, exact: true }) });
const pull = async (at: ReturnType<typeof plate>, name: string, key: string, times = 1) => {
  await at.getByRole("slider", { name, exact: true }).focus();
  for (let i = 0; i < times; i++) await at.page().keyboard.press(key);
};

test("stairs and diagonal: waves, quotients and a way of the reader's own", async ({ page }) => {
  await open(page, "/read/dev.ana.exchange.derivative.stairs-and-diagonal");
  const waves = plate(page, "The number n of the wave");
  await expect(waves).toContainText("The slope at 0 is always 1.");
  await pull(waves, "The power with which the waves become narrow", "ArrowRight", 2);
  await expect(waves).toContainText("the slope at 0 grows beyond every bound");
  const steps = plate(page, "The place c");
  await steps.getByRole("button", { name: "only the heights are close" }).click();
  await pull(steps, "The place x", "ArrowLeft", 28);
  await expect(steps).toContainText("the curve lies outside the dotted wedge");
  const way = plate(page, "The corner of the way");
  await expect(way).toContainText("Its length is about 1.539");
  await pull(way, "How often the copies were halved", "ArrowRight", 6);
  await expect(way).toContainText("Its length is about 1.539, as before.");
});

test("coins and debts: a piece of the table, the staircase, the heaps", async ({ page }) => {
  await open(page, "/read/dev.ana.exchange.double-sum.coins-and-debts");
  const pieces = plate(page, "The corner of the piece");
  await expect(pieces.first()).toContainText("The piece is worth 1.");
  await pull(pieces.first(), "The corner of the piece", "ArrowRight");
  await expect(pieces.first()).toContainText("The piece is worth 0.");
  await expect(pieces.last()).toContainText("So the total is 0 for everybody.");
  const stairs = plate(page, "The chance of heads, in tenths");
  await pull(stairs, "The chance of heads, in tenths", "ArrowLeft");
  await expect(stairs).toContainText("All together you pay 2.50 euros on average.");
  await stairs.getByRole("button", { name: "cut into columns" }).click();
  await expect(stairs).toContainText("Throw 2 takes place with a chance of 0.6000");
  const heaps = plate(page, "The number x");
  await pull(heaps, "The number x", "ArrowLeft", 8);
  await expect(heaps).toContainText("The heaps are positive and negative in turn");
});

test("syrup and water: ways to the corner, and one number for all places", async ({ page }) => {
  await open(page, "/read/dev.ana.exchange.limits.syrup-and-water");
  const jug = page.locator(".plate", { hasText: "Pour as you like." });
  for (let i = 0; i < 3; i++) await jug.getByRole("button", { name: "Double both" }).click();
  await expect(jug).toContainText("you bring 1/4 to the corner");
  for (let i = 0; i < 3; i++) await jug.getByRole("button", { name: "Double the water" }).click();
  await expect(jug).toContainText("the share goes to 0");
  for (let i = 0; i < 18; i++) await jug.getByRole("button", { name: "Double the syrup" }).click();
  await expect(jug).toContainText("The share of syrup is 32768/32771.");
  const all = plate(page, "Your place");
  await expect(all).toContainText("At 0.25 you are in the strip for good from number 8 on.");
  await pull(all, "Your place", "ArrowLeft", 24);
  await expect(all).toContainText("for good from number 181 on");
  await all.getByRole("button", { name: "tents that sink" }).click();
  await expect(all).toContainText("And number 11 serves for every place");
});
