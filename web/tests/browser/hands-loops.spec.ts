import { expect, test } from "@playwright/test";
import { open } from "./plates";

const read = (id: string) => `/read/dev.top.${id}`;

test("a hurried round is overlooked if the notes are too few", async ({ page }) => {
  await open(page, read("loops.degree-homotopy.four-bearings"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("True turns: −2. The keeper’s sum: 1.");
  await plate.getByRole("button", { name: "once around" }).click();
  await plate.getByRole("button", { name: "13 notes" }).click();
  await expect(plate).toContainText("True turns: 1. The keeper’s sum: 1.");
  await plate.getByRole("button", { name: "there and back" }).click();
  await plate.getByRole("button", { name: "4 notes" }).click();
  await expect(plate).toContainText("The number is right, but the first and the last short angle are not.");
  await plate.getByRole("button", { name: "with a hurried round" }).click();
  await plate.getByRole("button", { name: "25 notes" }).click();
  await expect(plate).toContainText("True turns: 2. The keeper’s sum: 0.");
  await plate.getByRole("button", { name: "49 notes" }).click();
  await expect(plate).toContainText("True turns: 2. The keeper’s sum: 2.");
});

test("the number of turns falls when the image passes through 0", async ({ page }) => {
  await open(page, read("turns.zero-inside.five-rounds"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Radius 1.50: the image turns 5 times around 0");
  await plate.getByRole("slider", { name: "The radius" }).focus();
  for (let i = 0; i < 10; i++) await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("the image passes through 0");
  await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("the image turns once around 0");
});

test("the turns of the two pictures add up to 2", async ({ page }) => {
  await open(page, read("loops.borsuk-ulam.equally-warm"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Turns in the north 1, in the south 1");
  await plate.getByRole("button", { name: "−2" }).click();
  await expect(plate).toContainText("Turns in the north −1, in the south 3");
});

test("another timetable on the same route", async ({ page }) => {
  await open(page, read("loops.group.forget-the-timetable"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("The loops change at the times 0.25 and 0.5.");
  await plate.getByRole("slider", { name: "Time and timetable" }).focus();
  for (let i = 0; i < 20; i++) await page.keyboard.press("ArrowUp");
  await expect(plate).toContainText("The loops change at the times 0.5 and 0.75. This is α(βγ).");
});

test("the rim of a twisted band closes after two rounds", async ({ page }) => {
  await open(page, read("turns.moebius-rim.which-strip"));
  const plate = page.locator(".plate").first();
  await plate.getByRole("slider", { name: "The walk along the rim" }).focus();
  for (let i = 0; i < 12; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("One round, and you are opposite the place where you began");
  for (let i = 0; i < 24; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("Back after two rounds");
});

test("short pieces do not reach the opposite point", async ({ page }) => {
  await open(page, read("loops.sphere.touch-everything"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Some piece moves farther than 1");
  await plate.getByRole("button", { name: "64 pieces" }).click();
  await expect(plate).toContainText("No piece reaches the point opposite to its beginning.");
});

test("the roots do not come back along the cord", async ({ page }) => {
  await open(page, read("turns.two-nails.picture-on-two-nails"));
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "the cord" }).click();
  await expect(plate).toContainText("√3 has gone to −√3");
  await expect(plate).toContainText("Turns around 2: 0, around −2: 0. So this loop is caught.");
  await plate.getByRole("button", { name: "clear" }).click();
  await plate.getByRole("button", { name: "a", exact: true }).click();
  await plate.getByRole("button", { name: "a", exact: true }).click();
  await expect(plate).toContainText("every root is back");
  await expect(plate).toContainText("Turns around 2: 2");
});
