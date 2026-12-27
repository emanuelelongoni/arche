import { expect, test, type Locator, type Page } from "@playwright/test";
import { open } from "./plates";

const press = async (page: Page, slider: Locator, key: string, times: number) => {
  await slider.focus();
  for (let i = 0; i < times; i++) await page.keyboard.press(key);
};
/** Pulls something by so many pixels, as a mouse or a pen does it. */
const pull = async (page: Page, what: Locator, dx: number, dy: number) => {
  await what.scrollIntoViewIfNeeded();
  const b = (await what.boundingBox())!;
  const [x, y] = [b.x + b.width / 2, b.y + b.height / 2];
  await page.mouse.move(x, y);
  await page.mouse.down();
  await page.mouse.move(x + dx, y + dy, { steps: 5 });
  await page.mouse.up();
};
const plate = (page: Page, slider: string) => page.locator(".plate", { has: page.getByRole("slider", { name: slider }) });

test("a week of the reader's, and a cellar that is late", async ({ page }) => {
  await open(page, "/read/dev.ana.rates.memory.cellar-in-october");
  const week = plate(page, "The halving time in days");
  await expect(week.locator(".big")).toHaveText("At the end the room has 5.3 degrees.");
  await week.getByRole("button", { name: "always 10 degrees" }).click();
  await press(page, week.getByRole("slider", { name: "The halving time in days" }), "ArrowRight", 9);
  await expect(week).toContainText("never colder than 10 and never warmer than 26");
  await expect(week).toContainText("The largest single weight is that of the beginning.");

  const cellar = plate(page, "The warmest day of the cellar");
  await expect(cellar).toContainText("halves a gap in about 150 days");
  await pull(page, cellar.getByRole("slider", { name: "The warmest day of the cellar" }), 300, 0);
  await expect(cellar.locator(".big")).toHaveText("Warmest on 14 October, 91 days late.");
  await expect(cellar).toContainText("This law cannot do that");
});

test("puffs in the wrong rhythm undo themselves, and a push finds the peak", async ({ page }) => {
  await open(page, "/read/dev.ana.rates.push.breath-and-hammer");
  const puffs = plate(page, "Full turns between two puffs, in hundredths");
  const many = puffs.getByRole("slider", { name: "Puffs", exact: true });
  await many.fill("10");
  await expect(puffs.locator(".big")).toHaveText("After 10 puffs the hammer is at rest again.");
  await puffs.getByRole("button", { name: "once in each turn" }).click();
  await many.fill("30");
  await expect(puffs.locator(".big")).toHaveText("After 30 puffs the swing is 30.00 times as wide as after one.");
  await puffs.getByRole("button", { name: "each turn loses 5 percent" }).click();
  await expect(puffs).toContainText("the width stays below 20");

  const push = plate(page, "The rhythm of the push");
  await push.getByRole("button", { name: "in its own rhythm" }).click();
  await expect(push).toContainText("late by exactly a quarter of a turn");
  await expect(push.locator(".big")).toContainText("The swing goes 5.00 times as far");
  await press(page, push.getByRole("slider", { name: "The friction c in units of ω₀" }), "ArrowRight", 14);
  await expect(push).toContainText("there is no peak");
});

test("a state has one path, and two pictures can be too few", async ({ page }) => {
  await open(page, "/read/dev.phys.force.two-pictures.ball-in-the-air");
  const plane = plate(page, "The state at the beginning");
  await plane.getByRole("slider", { name: "Time" }).fill("100");
  await plane.getByRole("button", { name: "a hilltop" }).click();
  const state = plane.getByRole("slider", { name: "The state at the beginning" });
  await press(page, state, "ArrowLeft", 4);
  await press(page, state, "ArrowDown", 4);
  await expect(plane.locator(".big")).toHaveText("Here nothing pulls, and nothing moves. The path is a single point.");

  const two = plate(page, "The place in the second picture");
  await expect(two.locator(".big")).toHaveText("Exactly one motion fits both pictures.");
  await two.getByRole("button", { name: "half a turn" }).click();
  await expect(two.locator(".big")).toHaveText("Infinitely many motions fit both pictures.");
  await pull(page, two.getByRole("slider", { name: "The place in the second picture" }), 0, -60);
  await expect(two.locator(".big")).toHaveText("No motion fits both pictures.");
});

test("a hill of the reader's: to and fro, not at all, and never at the summit", async ({ page }) => {
  await open(page, "/read/dev.phys.force.turning.just-enough");
  const hill = plate(page, "The energy");
  await expect(hill.locator(".big")).toContainText("It runs to and fro between");
  await hill.getByRole("button", { name: "exactly the summit" }).click();
  await expect(hill.locator(".big")).toHaveText("It comes nearer and nearer to the summit at 3.00 and never arrives.");
  await press(page, hill.getByRole("slider", { name: "The energy" }), "ArrowDown", 30);
  await expect(hill.locator(".big")).toHaveText("The body cannot be here with this energy.");
  await press(page, hill.getByRole("slider", { name: "The energy" }), "ArrowUp", 40);
  await expect(hill.locator(".big")).toContainText("It runs to and fro between 0.");
  await hill.getByRole("button", { name: "exactly the summit" }).click();
  await press(page, hill.getByRole("slider", { name: "The place of the body" }), "ArrowRight", 20);
  await expect(hill.locator(".big")).toHaveText("It lies still, and it has always been here.");
});

test("two bodies, and a rocket in pieces and in stages", async ({ page }) => {
  await open(page, "/read/dev.phys.force.two-bodies.throw-the-road-away");
  const pair = plate(page, "How many times as heavy the one body is");
  await pair.getByRole("button", { name: "Jupiter and Sun" }).click();
  await expect(pair).toContainText("742,000 kilometres away from the cross");
  await expect(pair).toContainText("just outside of it");
  await pair.getByRole("button", { name: "Moon and Earth" }).click();
  await expect(pair).toContainText("the cross lies inside of it");
  const rocket = plate(page, "The number of equal pieces");
  await expect(rocket.locator(".big")).toHaveText("The rocket gains 0.583 times the speed of its gas.");
  await rocket.getByRole("button", { name: "nine tenths, 100 pieces" }).click();
  await expect(rocket).toContainText("Now it is faster than its own gas");
  const stages = page.locator(".plate", { hasText: "A hundred tons" });
  await stages.getByRole("button", { name: "ten" }).click();
  await expect(stages).toContainText("come nearer to 4.09, and no further");
});

test("walks through a wind, and round an island", async ({ page }) => {
  await open(page, "/read/dev.ana.flux.work.round-the-lake");
  const both = page.locator(".plate", { has: page.getByRole("slider", { name: "Corner 1 of the walk" }) });
  await expect(both).toHaveCount(2);
  await expect(both.nth(0).locator(".big")).toHaveText("The work round the walk is 0.00.");
  await pull(page, both.nth(0).getByRole("slider", { name: "Corner 4 of the walk" }), 60, 40);
  await expect(both.nth(0).locator(".big")).toHaveText("The work round the walk is 0.00.");
  await both.nth(0).getByRole("button", { name: "turning wind" }).click();
  await expect(both.nth(0)).toContainText("the work is the area inside");
  await expect(both.nth(1).locator(".big")).toContainText("6.28, that is 2π");
  await both.nth(1).getByRole("button", { name: "past it" }).click();
  await expect(both.nth(1).locator(".big")).toHaveText("The work round the walk is 0.00.");
  await press(page, both.nth(1).getByRole("slider", { name: "Corner 2 of the walk" }), "ArrowDown", 3);
  await expect(both.nth(1).locator(".big")).toHaveText("Your walk runs over the island.");
});

test("squares are coloured, and the wheel goes round a lake", async ({ page }) => {
  await open(page, "/read/dev.ana.flux.green.the-wheel-knows");
  const squares = page.locator(".plate", { hasText: "Press squares" });
  await squares.getByRole("checkbox", { name: "Column 5, row 3" }).click();
  await expect(squares.locator(".big")).toHaveText("3 squares, and the border walk tells it.");
  await expect(squares).toContainText("5 − 2 = 3");
  await page.keyboard.press(" ");
  await expect(squares.locator(".big")).toHaveText("2 squares, and the border walk tells it.");
  const wheel = plate(page, "The pole");
  await wheel.getByRole("slider", { name: "Pin" }).fill("100");
  await expect(wheel).toContainText("The two agree.");
  await pull(page, wheel.getByRole("slider", { name: "The pole" }), -60, -300);
  await expect(wheel.locator(".big")).toBeVisible();
});

test("down a shaft, and in the hollow", async ({ page }) => {
  await open(page, "/read/dev.ana.flux.shell.apple-and-earth");
  const earth = plate(page, "Where you are");
  await expect(earth).toContainText("So the pull grows at first on the way down.");
  await earth.getByRole("button", { name: "even" }).click();
  await expect(earth).toContainText("So the pull gets weaker at first on the way down.");
  await earth.getByRole("button", { name: "hollow" }).click();
  await press(page, earth.getByRole("slider", { name: "Where you are" }), "ArrowLeft", 50);
  await expect(earth).toContainText("there is no pull anywhere in it");
  await expect(earth.locator(".big")).toContainText("the pull is 0.00");
});

test("a bump runs with one speed only", async ({ page }) => {
  await open(page, "/read/dev.ana.flux.light.two-measurements");
  const bump = plate(page, "The speed of the bump, in hundredths of 1/√(ε₀μ₀)");
  await expect(bump.locator(".big")).toContainText("Such a bump does not exist.");
  await bump.getByRole("button", { name: "c", exact: true }).click();
  await expect(bump.locator(".big")).toHaveText("The two laws agree. This bump can run.");
  await press(page, bump.getByRole("slider", { name: "The speed of the bump, in hundredths of 1/√(ε₀μ₀)" }), "ArrowRight", 1);
  await expect(bump).toContainText("It is too fast.");
});
