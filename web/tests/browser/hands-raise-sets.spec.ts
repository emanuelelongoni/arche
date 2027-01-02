import { expect, test, type Locator, type Page } from "@playwright/test";
import { open as alive } from "./plates";

const open = (page: Page, id: string) => alive(page, `/read/dev.${id}`);
/** The plate that holds these words. */
const plate = (page: Page, words: string) => page.locator(".plate", { hasText: words });
const press = (at: Locator, name: string) => at.getByRole("button", { name, exact: true }).click();
const key = async (page: Page, at: Locator, ...keys: string[]) => {
  await at.focus();
  for (const k of keys) await page.keyboard.press(k);
};

test("a town of one's own bears an instruction or not, and gets one house more when it remembers", async ({ page }) => {
  await open(page, "set.numbers.recursion.postman");
  const [town, memory] = [plate(page, "Pull a house sideways"), plate(page, "Let each house remember")];
  await expect(town).toContainText("Two values are due at house 2: 4 and 64.");
  await expect(town).toContainText("The 4 came from house 1, and the 64 comes from house 5.");
  await press(town, "a circle");
  await expect(town).toContainText("The 1 is the first value, and the 64 comes from house 5.");
  // The finger pulls the sign of house 2 back to house 0: a circle of three.
  const two = (await town.getByRole("slider", { name: "The sign of house 2" }).boundingBox())!;
  const zero = (await town.getByRole("slider", { name: "The sign of house 0" }).boundingBox())!;
  await page.mouse.move(two.x + two.width / 2, two.y + 50);
  await page.mouse.down();
  await page.mouse.move(zero.x + zero.width / 2, zero.y + 50, { steps: 6 });
  await page.mouse.up();
  await press(town, "1, −1, 1, −1, …");
  await expect(town).toContainText("Two values are due at house 0: 1 and −1.");
  await press(town, "0, 1, 2, 0, 1, 2, …");
  await expect(town).toContainText("The walk never brings two values to one house.");
  await expect(town).toContainText("dashed walls");
  await press(memory, "one house");
  await expect(memory).toContainText("1 house: none before the circle, and 1 in it.");
  await press(memory, "Remember");
  await expect(memory).toContainText("2 houses: 1 before the circle, and 1 in it.");
  await press(memory, "your town");
  await press(memory, "Remember");
  await expect(memory).toContainText("4 houses: 1 before the circle, and 3 in it.");
  await key(page, town.getByRole("slider", { name: "The sign of house 2" }), "ArrowRight");
  await expect(memory).toContainText("4 houses: 2 before the circle, and 2 in it.");
  await press(town, "a road without end");
  await expect(memory).toContainText("Nothing has been gained.");
});
