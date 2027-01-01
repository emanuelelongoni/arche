import { expect, test } from "@playwright/test";
import { open } from "./plates";

const read = (id: string) => `/read/dev.top.mapping.${id}`;

test("two forms are enough if the spot fades", async ({ page }) => {
  await open(page, read("compact-films.bright-ridge"));
  const plate = page.locator(".plate").nth(1);
  const pixel = plate.getByRole("slider", { name: "The pixel that is asked" });
  await pixel.focus();
  for (let i = 0; i < 20; i++) await page.keyboard.press("ArrowLeft");
  await plate.getByRole("button", { name: "Read this form" }).click();
  await expect(plate).toContainText("They do not yet cover the strip.");
  await pixel.focus();
  for (let i = 0; i < 40; i++) await page.keyboard.press("ArrowLeft");
  await plate.getByRole("button", { name: "Read this form" }).click();
  await expect(plate).toContainText("2 forms are enough.");
  await plate.getByRole("button", { name: "the spot keeps its light" }).click();
  await expect(plate).toContainText("The pixel 0 has no answer.");
});

test("a wish for the whole line stops the turning line", async ({ page }) => {
  await open(page, read("wishes.turning-line"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Around each time that grants it there are others.");
  await plate.getByRole("button", { name: "all places of the line" }).click();
  await expect(plate).toContainText("only the time 0 grants it");
});

test("a neighbourhood that is known first cannot avoid the tents", async ({ page }) => {
  await open(page, read("locally-compact.tents-over-holes"));
  const plate = page.locator(".plate").first();
  const end = plate.getByRole("slider", { name: "The end of the neighbourhood of 0" });
  await end.focus();
  for (let i = 0; i < 40; i++) await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("on, all tents stay below 1 on this neighbourhood.");
  await plate.getByRole("button", { name: "first the neighbourhood" }).click();
  await expect(plate).toContainText("higher than 1");
});

test("a list with neighbours that differ by one, and a margin that shrinks", async ({ page }) => {
  await open(page, read("ascoli.notes-in-a-grid"));
  const notes = page.locator(".plate").first();
  await notes.getByRole("slider", { name: "The number at the place 0/10" }).focus();
  for (let i = 0; i < 4; i++) await page.keyboard.press("ArrowUp");
  await expect(notes.getByRole("slider", { name: "The number at the place 1/10" })).toHaveAttribute("aria-valuenow", "6");
  await expect(notes).toContainText("never differ by more than 0.20");
  const margin = page.locator(".plate").nth(1);
  await margin.getByRole("slider", { name: "The place" }).focus();
  for (let i = 0; i < 20; i++) await page.keyboard.press("ArrowRight");
  await expect(margin).toContainText("to 1.00 form a common margin");
});

test("the attempts jump, and the polygons arrive", async ({ page }) => {
  await open(page, read("attempts.two-buckets"));
  const plate = page.locator(".plate").first();
  await plate.getByRole("slider", { name: "The number of the attempt" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("Attempt 5 begins at 0.");
  await plate.getByRole("button", { name: "the bucket that runs out" }).click();
  await expect(plate).toContainText("With 5 steps");
});

test("the disc comes back within the number of arcs", async ({ page }) => {
  await open(page, read("isometry-group.forty-four-turns"));
  const plate = page.locator(".plate").first();
  await plate.getByRole("slider", { name: "The number of turns" }).focus();
  for (let i = 0; i < 14; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("After 19 turns the disc is less than 10° from its start.");
});

test("a slid walk breaks where the friends are opposite", async ({ page }) => {
  await open(page, read("never-opposite.cord-over-a-pond"));
  const plate = page.locator(".plate").first();
  const slide = plate.getByRole("slider", { name: "The part of the shorter arc" });
  await slide.focus();
  await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("The slid walk is unbroken");
  await plate.getByRole("button", { name: "twice" }).click();
  await slide.focus();
  await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("there the slid walk jumps");
});

test("a late loop answers each neighbourhood of the nail", async ({ page }) => {
  await open(page, read("glue-and-move.one-nail"));
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "Ask for an answer" }).click();
  await expect(plate).toContainText("Near the number 2,");
  await plate.getByRole("button", { name: "c/2ⁿ" }).click();
  await expect(plate).toContainText("Do you believe");
  const span = plate.getByRole("slider", { name: "The end of the span of time" });
  await span.focus();
  for (let i = 0; i < 70; i++) await page.keyboard.press("ArrowDown");
  await plate.getByRole("button", { name: "Ask for an answer" }).click();
  await expect(plate).toContainText("Near the number 15,");
});
