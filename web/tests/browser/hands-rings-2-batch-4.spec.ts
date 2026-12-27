import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const plates = (page: Page) => page.locator(".plate");
const press = (at: { getByRole: Page["getByRole"] }, name: string) => at.getByRole("button", { name, exact: true }).click();

test("a coin is moved until the two coins pay everything", async ({ page }) => {
  await open(page, "/read/dev.mod.free.basis.exactly-one-way");
  const plate = plates(page).nth(0);
  await expect(plate).toContainText("They leave gaps.");
  await plate.getByRole("slider", { name: "The first coin" }).focus();
  await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("The two coins are a basis.");
});

test("moves of the hotel are put together", async ({ page }) => {
  await open(page, "/read/dev.mod.free.rank.how-many");
  const plate = plates(page).nth(1);
  await press(plate, "Begin again");
  await press(plate, "Then t");
  await press(plate, "Then q");
  await expect(plate).toContainText("qt = 1");
  await press(plate, "Then t");
  await press(plate, "Then p");
  await expect(plate).toContainText("ptqt = 0");
});

test("wires are set aside until a tree is left", async ({ page }) => {
  await open(page, "/read/dev.mod.sequences.graph.nine-junctions");
  const plate = plates(page).nth(2);
  await press(plate, "only three");
  await expect(plate).toContainText("There is still a loop.");
  await plate.getByRole("button", { name: /^Wire from 4 to 5/ }).focus();
  await page.keyboard.press("Enter");
  await expect(plate).toContainText("The tree has no choice.");
});

test("a small clock is changed until the two tell the time", async ({ page }) => {
  await open(page, "/read/dev.mod.sequences.sections.two-small-clocks");
  const plate = plates(page).nth(1);
  await expect(plate).toContainText("The two clocks do not tell the time.");
  await plate.getByRole("slider", { name: "The hours of the second small clock" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("The hour 6 stands over 1");
});
