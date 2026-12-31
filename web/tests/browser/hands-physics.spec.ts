import { expect, test, type Locator, type Page } from "@playwright/test";
import { listed } from "../../lib/subjectKeys";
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

test("the last day depends on what one knows, and one power speaks of both ends", async ({ page }) => {
  await open(page, "/read/dev.ana.rates.travel-time.the-last-friday");
  const data = page.locator(".plate", { hasText: "They announce the year" });
  await expect(data.locator(".big")).toHaveText("They announce the year 2020.");
  await data.getByRole("button", { name: "everything" }).click();
  await expect(data.locator(".big")).toHaveText("They announce the year 2028.");
  await pull(page, data.getByRole("slider", { name: "The last year they know, on the line of years" }), -60, 0);
  await expect(data.locator(".big")).not.toHaveText("They announce the year 2028.");

  const ends = page.locator(".plate", { has: page.getByRole("slider", { name: "The power in the law" }) });
  await expect(ends).toHaveCount(2);
  await expect(ends.nth(0)).toContainText("The whole area is 2.00.");
  await press(page, ends.nth(0).getByRole("slider", { name: "The power in the law" }), "ArrowLeft", 5);
  await expect(ends.nth(0)).toContainText("There is no last day.");
  await expect(ends.nth(1)).toContainText("With the power 1 neither end can be reached");
  await press(page, ends.nth(1).getByRole("slider", { name: "The power in the law" }), "ArrowLeft", 5);
  await expect(ends.nth(1)).toContainText("It arrives at 0 after 2.00 units of time.");
  await expect(ends.nth(1)).toContainText("This is the bucket");
});

test("a law that the reader draws says where the motion goes", async ({ page }) => {
  await open(page, "/read/dev.ana.rates.travel-time.the-last-friday");
  const law = page.locator(".plate", { hasText: "Draw your own rule" });
  await expect(law.locator(".big")).toHaveText("It approaches 3 and never arrives.");
  await pull(page, law.getByRole("slider", { name: "The rate at 3" }), 0, -70);
  await expect(law.locator(".big")).not.toHaveText("It approaches 3 and never arrives.");
  await law.getByRole("button", { name: "a rest that repels" }).click();
  await press(page, law.getByRole("slider", { name: "The rate at 0" }), "ArrowUp", 4);
  await press(page, law.getByRole("slider", { name: "Where the motion begins" }), "ArrowLeft", 22);
  await expect(law.locator(".big")).toHaveText("It approaches 1⁄3 and never arrives.");
  await press(page, law.getByRole("slider", { name: "Where the motion begins" }), "ArrowRight", 3);
  await expect(law.locator(".big")).toHaveText("It stays where it is.");
  await expect(law.getByRole("slider", { name: "Where the motion begins" })).toHaveAttribute("aria-valuetext", "1/3");
  await law.getByRole("button", { name: "a whole piece of rest" }).click();
  await press(page, law.getByRole("slider", { name: "Where the motion begins" }), "ArrowRight", 7);
  await expect(law.locator(".big")).toHaveText("It stays where it is.");
});

test("a longer arrow swings further and not longer, and the reader's valley goes on", async ({ page }) => {
  await open(page, "/read/dev.ana.rates.swing.the-shadow-of-a-wheel");
  const wheel = page.locator(".plate", { hasText: "Pull the tip of the arrow" });
  await wheel.getByRole("button", { name: "only let go" }).click();
  await expect(wheel.locator(".big")).toHaveText("It swings out to 4 on both sides, and is back after the time 6.28.");
  await press(page, wheel.getByRole("slider", { name: "The tip of the arrow" }), "ArrowUp", 6);
  await expect(wheel.locator(".big")).toHaveText("It swings out to 5 on both sides, and is back after the time 6.28.");
  await wheel.getByRole("button", { name: "neither" }).click();
  await expect(wheel).toContainText("The weight rests");

  const valleys = page.locator(".plate", { has: page.getByRole("slider", { name: "How far out the thing is let go" }) });
  await expect(valleys).toHaveCount(2);
  await valleys.nth(0).getByRole("button", { name: "keys on a thread" }).click();
  await expect(valleys.nth(1)).toContainText("6.6 percent longer than the spring");
  // At a level place the thing stays, and a time beyond the picture is written in it.
  const [low, high] = ["left", "right"].map((side) => valleys.nth(0).getByRole("slider", { name: `The height of the valley on the ${side}` }));
  await valleys.nth(0).getByRole("button", { name: "steeper outside" }).click();
  await press(page, low, "ArrowDown", 11);
  await press(page, high, "ArrowDown", 11);
  await expect(valleys.nth(0).locator(".big")).toHaveText("Let go at 1, it stays there. The valley is level at this place.");
  // From 1 this one nears −3 for ever: the curve is cut there, and no time is given.
  await valleys.nth(0).getByRole("button", { name: "steeper outside" }).click();
  await press(page, low, "ArrowDown", 5);
  await press(page, high, "ArrowUp", 11);
  await press(page, valleys.nth(1).getByRole("slider", { name: "The second derivative at the bottom" }), "ArrowRight", 8);
  await expect(valleys.nth(1).locator(".big")).toHaveText("Let go at 1, it comes nearer and nearer to −3, and never arrives.");
  await expect(valleys.nth(1).locator("svg text", { hasText: "no swing about 0" })).toBeVisible();
  await valleys.nth(1).getByRole("button", { name: "x⁴ : 4" }).click();
  const out = valleys.nth(1).getByRole("slider", { name: "How far out the thing is let go" });
  await press(page, out, "ArrowLeft", 18);
  await expect(valleys.nth(1).locator("svg text", { hasText: "74.16" })).toBeVisible();
  await expect(valleys.nth(0)).toContainText("There is no spring at the bottom of this one.");
  await press(page, out, "ArrowRight", 18);
  await expect(valleys.nth(1)).toContainText("Half as far out it would take 14.83, twice as long.");
  await pull(page, valleys.nth(1).getByRole("slider", { name: "The height of the valley on the left" }), 0, -60);
  await expect(valleys.nth(1)).toContainText("The second derivative at the bottom is");
});

test("the race and the fall answer for every height", async ({ page }) => {
  test.skip(!listed("phys"), "Physics is not on the site: lib/subjectKeys.ts.");
  await open(page, "/read/dev.phys.force.drag.four-against-one");
  const race = page.locator(".plate", { hasText: "Let them fall" });
  await expect(race.locator(".big")).toHaveText("The single one arrives first, by 0.10 seconds.");
  await race.getByRole("button", { name: "goes with v", exact: true }).click();
  await expect(race.locator(".big")).toHaveText("The 4 arrive first, by 0.07 seconds.");
  await pull(page, race.getByRole("slider", { name: "The height on the left" }), 0, -100);
  await expect(race.locator(".big")).toHaveText(/^The single one arrives first/);

  const fall = page.locator(".plate", { hasText: "Choose a body" });
  await expect(fall.locator(".big")).toHaveText("A tennis ball falls 2 metres. Here you may leave the air out: it costs less than one percent of the time.");
  await fall.getByRole("button", { name: "a paper case" }).click();
  await expect(fall.locator(".big")).toHaveText("A paper case falls 2 metres. Here it arrives almost at its final speed.");
  await press(page, fall.getByRole("slider", { name: "The height of the fall" }), "ArrowLeft", 12);
  await expect(fall.locator(".big")).toContainText("Here you must reckon with the air");
});
