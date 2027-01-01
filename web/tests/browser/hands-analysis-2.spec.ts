import { expect, test, type Locator, type Page } from "@playwright/test";
import { listed } from "../../lib/subjectKeys";
import { open } from "./plates";

const press = (at: Locator, name: string) => at.getByRole("button", { name, exact: true }).click();
/** Changes something that can be taken in hand by so many steps, with the arrow keys. */
async function step(page: Page, at: Locator, name: string, key: string, times = 1) {
  await at.getByRole("slider", { name, exact: true }).focus();
  for (let i = 0; i < times; i++) await page.keyboard.press(key);
}
const said = (page: Page, slider: string) => page.locator(".plate", { has: page.getByRole("slider", { name: slider, exact: true }) });

test("the door is best where the slowest solution dies out fastest", async ({ page }) => {
  await open(page, "/read/dev.ana.ode.constant-coefficients.the-lost-solution");
  const plate = said(page, "How much the oil brakes");
  await expect(plate.locator(".big")).toHaveText("c = 0.3: the door swings through, again and again.");
  await step(page, plate, "How much the oil brakes", "ArrowRight", 14);
  await expect(plate.locator(".big")).toHaveText("c = 1: the best door, and the lost solution.");
});

test("a purse that is changed in one part is changed in the other", async ({ page }) => {
  await open(page, "/read/dev.ana.measure.monotone.sorted-coins");
  const plates = said(page, "Column 1");
  await expect(plates).toHaveCount(2);
  await expect(plates.nth(0).locator(".big")).toContainText("= 21.");
  await step(page, plates.nth(0), "Column 1", "ArrowUp", 2);
  await expect(plates.nth(0).locator(".big")).toContainText("= 23.");
  await expect(plates.nth(1).locator(".big")).toContainText("= 23.");
});

test("the boat finds the mirror, and an invented ending is refused by the boats", async ({ page }) => {
  test.skip(!listed("phys"), "Physics is not on the site: lib/subjectKeys.ts.");
  await open(page, "/read/dev.phys.observers.elastic.from-a-boat");
  const mirror = said(page, "Velocity of the first ball");
  await expect(mirror.locator(".big")).toHaveText("4 and 0: no mirror.");
  await step(page, mirror, "Velocity of your boat", "ArrowRight", 4);
  await expect(mirror).toContainText("on the bank it is 0 and 4. They have exchanged their velocities.");
  const end = said(page, "Mass of the first body afterwards");
  await expect(end.locator(".big")).toHaveText("The boats do not agree.");
  await press(end, "they stick together");
  await expect(end.locator(".big")).toHaveText("All boats find the same loss.");
  await step(page, end, "Mass of the first body afterwards", "ArrowLeft");
  await expect(end).toContainText("the curve is bent");
});

test("a runner beside a throw sees a plain fall, also by hand", async ({ page }) => {
  test.skip(!listed("phys"), "Physics is not on the site: lib/subjectKeys.ts.");
  await open(page, "/read/dev.phys.observers.free-fall.below-decks");
  const plate = said(page, "Your own velocity");
  await step(page, plate, "Your own velocity", "ArrowRight", 6);
  await expect(plate.locator(".big")).toHaveText("For you it only goes up and down.");
  const tip = plate.getByRole("slider", { name: "The velocity of the throw" });
  await tip.scrollIntoViewIfNeeded();
  const b = (await tip.boundingBox())!;
  await page.mouse.move(b.x + b.width / 2, b.y + b.height / 2);
  await page.mouse.down();
  await page.mouse.move(b.x + b.width / 2 + 60, b.y + b.height / 2, { steps: 5 });
  await page.mouse.up();
  await expect(plate.locator(".big")).toContainText("a parabola");
});

test("in the units of the swing itself every thread gives the same number", async ({ page }) => {
  test.skip(!listed("phys"), "Physics is not on the site: lib/subjectKeys.ts.");
  await open(page, "/read/dev.phys.observers.one-constant.keys-on-a-string");
  const plate = said(page, "Length of the thread in metres");
  for (const u of ["the thread itself", "the time that makes g = 1", "the keys"]) await press(plate, u);
  await expect(plate.locator(".big")).toHaveText("One swing takes 6.28 of your units of time.");
  await press(plate, "keys on the Moon");
  await step(page, plate, "Length of the thread in metres", "ArrowRight", 5);
  await expect(plate).toContainText("The thread is 3.5 metres long. In your units l = 1, m = 1, g = 1.");
  await expect(plate.locator(".big")).toHaveText("One swing takes 6.28 of your units of time.");
});

test("only the odd numbers and the steady motion pass the test of the slower camera", async ({ page }) => {
  test.skip(!listed("phys"), "Physics is not on the site: lib/subjectKeys.ts.");
  await open(page, "/read/dev.phys.observers.scale-free.film-without-a-clock");
  const plate = said(page, "How much more in each round");
  await expect(plate.locator(".big")).toHaveText("The film betrays the camera.");
  await step(page, plate, "How much more in each round", "ArrowRight", 2);
  await expect(plate.locator(".big")).toHaveText("Nobody can tell the cameras apart.");
  await step(page, plate, "How much more in each round", "ArrowRight");
  await expect(plate.locator(".big")).toHaveText("The film betrays the camera.");
});
