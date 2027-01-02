import { expect, test, type Locator, type Page } from "@playwright/test";
import { open } from "./plates";

/** The plates of a reading in which this group stands. */
const plates = async (page: Page, id: string, label: string) => {
  await open(page, `/read/${id}`);
  return page.locator(".plate", { has: page.getByRole("group", { name: label }) });
};
const press = (at: Locator, name: string) => at.getByRole("button", { name, exact: true }).click();

test("the outside taken three times, and a set that gives all fourteen", async ({ page }) => {
  const all = await plates(page, "dev.top.nearness.touching.from-outside", "Your set A");
  await expect(all).toHaveCount(2);
  const [three, fourteen] = [all.nth(0), all.nth(1)];
  await expect(three).toContainText("The third outside is the first again.");
  await expect(three).toContainText("it has lost 1");
  await press(three, "two slits");
  await expect(three).toContainText("the second outside has won 1 and 2.");
  await press(three, "an interval and a number");
  await expect(three).toContainText("The third outside is not the first.");
  await expect(three).toContainText("It has 4 in addition.");
  await press(three, "nothing");
  await expect(three).toContainText("Everything is outside the empty set");
  await expect(fourteen).toContainText("2 different sets.");

  // A slit at 1, the number 3, and fractions between 4 and 5. The set is the same in both plates.
  await press(three, "Between 0 and 1: nothing");
  await press(three, "Between 1 and 2: nothing");
  await expect(fourteen).toContainText("6 different sets.");
  await press(fourteen, "The number 3: out");
  await expect(fourteen).toContainText("10 different sets.");
  await press(fourteen, "Between 4 and 5: nothing");
  await press(fourteen, "Between 4 and 5: all numbers");
  await expect(fourteen).toContainText("Fourteen different sets. No set in any space gives more.");
});
