import { expect, test, type Locator, type Page } from "@playwright/test";
import { open } from "./plates";

/** The plate that holds these words. */
const plate = (page: Page, words: string) => page.locator(".plate", { hasText: words });
const press = (at: Locator, ...names: string[]) => names.reduce((before, name) => before.then(() => at.getByRole("button", { name, exact: true }).click()), Promise.resolve());

test("a lamp for the quiz needs a third state, and a rule builds its lamp or not", async ({ page }) => {
  await open(page, "/read/dev.cat.products.arrows.one-after-another");
  const lamp = plate(page, "Wire the lamp so that the first press wins");
  await expect(lamp).toContainText("A second press still counts.");
  await press(lamp, "From red, the blue button leads to blue", "From blue, the blue button leads to blue");
  await expect(lamp).toContainText("The two buttons do the same.");
  await press(lamp, "From blue, the blue button leads to red", "From blue, the red button leads to red", "Give the lamp one more state");
  await expect(lamp).toContainText("The two buttons do the same.");
  await press(lamp, "From dark, the red button leads to dark", "From dark, the blue button leads to dark", "From dark, the blue button leads to red");
  await expect(lamp).toContainText("The first press wins.");

  const rule = plate(page, "Can you repair the game");
  await expect(rule).toContainText("No lamp with three different buttons carries out this rule.");
  await expect(rule).toContainText("These three presses end in r or in p.");
  await press(rule, "first r, then p: p", "first r, then p: s", "first p, then r: p", "first p, then r: s");
  await expect(rule).toContainText("You are two changes away from the game");
  await press(rule, "first r, then p: r", "Show one");
  await expect(rule).toContainText("These three presses end in");
  await press(rule, "thirds of a turn");
  await expect(rule).toContainText("This lamp carries out the rule.");
});
