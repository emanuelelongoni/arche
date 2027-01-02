import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const plate = (page: Page, slider: string) => page.locator(".plate", { has: page.getByRole("slider", { name: slider, exact: true }) });
const pull = async (at: ReturnType<typeof plate>, name: string, key: string, times = 1) => {
  await at.getByRole("slider", { name, exact: true }).focus();
  for (let i = 0; i < times; i++) await at.page().keyboard.press(key);
};

test("two cameras: a line is turned until it fits, and the reader drives", async ({ page }) => {
  await open(page, "/read/dev.ana.deriv.mean-value.two-cameras");
  const line = plate(page, "The slope of the line");
  await expect(line).toContainText("This part does not go to 0.");
  await pull(line, "The slope of the line", "ArrowRight", 2);
  await expect(line).toContainText("The slope is 1.");
  await line.getByRole("button", { name: "|x| at 0" }).click();
  await expect(line).toContainText("Magnifying changes nothing.");
  const car = plate(page, "Where the car is after 1 minute");
  await expect(car).toContainText("Three times the needle shows 150");
  await car.getByRole("button", { name: "the needle may jump" }).click();
  await expect(car).toContainText("You did it.");
  await pull(car, "Where the car is after 1 minute", "ArrowUp", 3);
  await expect(car).toContainText("the needle stands at 150.");
});

test("what was dropped: other starts for the square, the tangents and the plane", async ({ page }) => {
  await open(page, "/read/dev.ana.deriv.newton.what-was-dropped");
  const side = plate(page, "The first side");
  await expect(side).toContainText("in the sense of 7 it solves");
  await pull(side, "The first side", "ArrowLeft", 3);
  await expect(side).toContainText("in no other sense");
  await pull(side, "The first side", "ArrowRight", 10);
  await expect(side).toContainText("in the sense of 7 and 17");
  const tangents = page.locator(".plate", { hasText: "follows the tangent to the axis" });
  await expect(tangents).toContainText("The walk goes to 1.414214…");
  await tangents.getByRole("button", { name: "x³ − 2x + 2" }).click();
  await expect(tangents).toContainText("The walk goes to and fro for ever.");
  const plane = plate(page, "Number of steps");
  await expect(plane).toContainText("−1 is nearer");
  await pull(plane, "The start", "ArrowRight", 2);
  await expect(plane).toContainText("the walk stays on the line");
  await pull(plane, "The start", "ArrowDown");
  await expect(plane).toContainText("After one step the walk is at 0, and breaks off.");
});

test("under your feet: a fall near 0, a turning chord, and four velocities", async ({ page }) => {
  await open(page, "/read/dev.ana.deriv.sign.under-your-feet");
  const fall = plate(page, "How often the interval was halved");
  await expect(fall).toContainText("Between 0.141311 and 0.208461 it falls.");
  await pull(fall, "How often the interval was halved", "ArrowRight", 4);
  await expect(fall).toContainText("nearly like a straight line");
  const chord = plate(page, "The slope c");
  await expect(chord).toContainText("it passes your c = 0.40");
  await chord.getByRole("button", { name: "a road that trembles at its start" }).click();
  await pull(chord, "The slope c", "ArrowDown", 2);
  await expect(chord).toContainText("it passes your c = 1.90");
  const arrows = plate(page, "The velocity after 0 seconds");
  await expect(arrows).toContainText("At no moment does the walker have it.");
  await pull(arrows, "The velocity after 1 second", "ArrowDown", 4);
  await pull(arrows, "The velocity after 2 seconds", "ArrowDown", 2);
  await pull(arrows, "The velocity after 3 seconds", "ArrowUp", 2);
  await expect(arrows).toContainText("Your arrows all end on one straight line");
});
