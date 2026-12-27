import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const press = async (page: Page, key: string, times = 1) => {
  for (let i = 0; i < times; i++) await page.keyboard.press(key);
};

test("the reader's own rope is the same in both parts, and a tone stops the shot at 0", async ({ page }) => {
  await open(page, "/read/dev.ana.ends.tones.half-turns");
  const plates = page.locator(".plate", { has: page.getByRole("slider", { name: "The pull in the middle" }) });
  await expect(plates).toHaveCount(2);
  await plates.nth(0).getByRole("button", { name: "an even string" }).click();
  await expect(plates.nth(1).locator(".big")).toHaveText("Your frequencies are as 1 : 2.00 : 3.00 : 4.00.");
  await plates.nth(0).getByRole("slider", { name: "The number λ" }).focus();
  await press(page, "Home");
  await expect(plates.nth(0)).toContainText("the shape has no still point");
  await plates.nth(0).getByRole("button", { name: "Go up to the next tone" }).click();
  await expect(plates.nth(0)).toContainText("This is your tone number 1.");
  await plates.nth(0).getByRole("button", { name: "Go up to the next tone" }).click();
  await expect(plates.nth(0)).toContainText("2 half turns, so there is one still point on the way, and 2 bellies.");
});

test("two places change their parts on every rope", async ({ page }) => {
  await open(page, "/read/dev.ana.ends.green.two-places");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "The first place" }) });
  await plate.getByRole("button", { name: "an even string" }).click();
  await expect(plate.locator(".big")).toHaveText("Both times it is 0.060.");
  await plate.getByRole("slider", { name: "The first place" }).focus();
  await press(page, "ArrowRight", 10);
  await expect(plate.locator(".big")).toHaveText("Both times it is 0.090.");
});

test("a finger where one plucked brings silence", async ({ page }) => {
  await open(page, "/read/dev.ana.spread.string.finger-in-the-middle");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "Where the finger touches" }) });
  await expect(plate.locator(".big")).toHaveText("The lowest tone left is number 2.");
  await plate.getByRole("button", { name: "both in the middle" }).click();
  await expect(plate.locator(".big")).toHaveText("Silence.");
  await plate.getByRole("slider", { name: "Where the finger touches" }).focus();
  await press(page, "ArrowLeft", 10);
  await expect(plate.locator(".big")).toHaveText("The lowest tone left is number 3.");
});

test("two jumps run, and the faster one catches the other", async ({ page }) => {
  await open(page, "/read/dev.ana.spread.shock.two-films");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "The time" }) });
  await plate.getByRole("button", { name: "two steps down" }).click();
  await expect(plate.locator(".big")).toHaveText("2 jumps run.");
  await plate.getByRole("slider", { name: "The time" }).focus();
  await press(page, "End");
  await expect(plate).toContainText("At 5.50 from 2.00 down to 0.00.");
  await plate.getByRole("button", { name: "only upwards" }).click();
  await expect(plate.locator(".big")).toHaveText("Nothing ever breaks.");
});

test("heat, thunder, plates and charges answer the reader's own example", async ({ page }) => {
  await open(page, "/read/dev.ana.spread.recover.two-rods");
  await page.getByRole("button", { name: "as much cold as heat" }).click();
  await expect(page.locator(".plate .big", { hasText: "Your amounts add up to 0." })).toBeVisible();
  await open(page, "/read/dev.ana.spread.space.thunder");
  await page.getByRole("button", { name: "an arc around you" }).click();
  await expect(page.locator(".plate .big", { hasText: "Nearly a single clap." })).toBeVisible();
  await open(page, "/read/dev.ana.spread.settle.four-plates");
  await page.getByRole("button", { name: "Go to the middle" }).click();
  await expect(page.locator(".plate .big", { hasText: "25.0 degrees at your point." })).toBeVisible();
  await open(page, "/read/dev.ana.spread.segment.shadow-of-a-circle");
  await page.getByRole("button", { name: "let them go" }).click();
  await expect(page.locator(".plate .big", { hasText: "Now nothing pushes any more." })).toBeVisible();
});

test("prices, a room and a hill answer the reader's own example", async ({ page }) => {
  await open(page, "/read/dev.ana.laplace.unique.price-of-promises");
  await page.getByRole("button", { name: "two rates" }).click();
  await expect(page.locator(".plate", { hasText: "This stream costs 0 at both your rates." })).toContainText("16.7 − 100 e−t + 100 e−2t.");
  await open(page, "/read/dev.ana.laplace.impulse.balloon-in-a-church");
  const room = page.locator(".plate", { has: page.getByRole("slider", { name: "The time that you listen to" }) });
  await expect(room).toContainText("2 · 0.25 + 1 · 0.75 + 1.5 · 1 = 2.75");
  await page.getByRole("slider", { name: "The strength of the echo" }).focus();
  await press(page, "ArrowRight", 4);
  await expect(page.locator(".plate", { hasText: "After 20 rounds the error is 21.00 thousandths." })).toContainText("No bound holds for every length.");
  await open(page, "/read/dev.ana.laplace.abel.hill-from-times");
  await page.getByRole("button", { name: "the cycloid" }).click();
  await expect(page.locator(".plate", { has: page.getByRole("button", { name: "the cycloid" }) })).toContainText("the two arrive at nearly the same moment");
});
