import { expect, test, type Locator, type Page } from "@playwright/test";
import { open } from "./plates";

const press = async (page: Page, at: Locator, key: string, n: number) => {
  await at.focus();
  for (let i = 0; i < n; i++) await page.keyboard.press(key);
};
const D = "/read/dev.ana.asymptotics.";
const plateOf = async (page: Page, id: string) => {
  await open(page, D + id);
  return page.locator(".plate").first();
};

test("the bright lamp takes the lead with the eighth copy", async ({ page }) => {
  const plate = await plateOf(page, "laplace.copy-of-a-copy");
  const copies = plate.getByRole("slider", { name: "The number of copies" });
  await press(page, copies, "ArrowRight", 7);
  await expect(plate).toContainText("The wide lamp leads.");
  await press(page, copies, "ArrowRight", 1);
  await expect(plate).toContainText("The bright lamp leads.");
});

test("far out the average lies nearly one unit beyond the edge", async ({ page }) => {
  const plate = await plateOf(page, "edge.just-past-the-border");
  await expect(plate).toContainText("The average lies 0.525 units beyond the edge.");
  await press(page, plate.getByRole("slider", { name: "The edge, in tenths" }), "ArrowRight", 70);
  await expect(plate).toContainText("The average lies 0.971 units beyond the edge.");
});

test("one stops at the smallest term", async ({ page }) => {
  const plate = await plateOf(page, "watson.stop-in-time");
  const terms = plate.getByRole("slider", { name: "How many terms are added" });
  await press(page, terms, "ArrowRight", 3);
  await expect(plate).toContainText("No other number of terms does better here.");
  await press(page, terms, "ArrowRight", 10);
  await expect(plate).toContainText("You have gone too far.");
});

test("each term begins late", async ({ page }) => {
  const plate = await plateOf(page, "borel.what-falls-too-fast");
  await press(page, plate.getByRole("slider", { name: "The large number" }), "ArrowRight", 34);
  await expect(plate).toContainText("was small when it began.");
});

test("four times as many guests, about twice as many watching", async ({ page }) => {
  const plate = await plateOf(page, "involutions.who-is-watching");
  await expect(plate).toContainText("On the average 4.05 people watch.");
  await press(page, plate.getByRole("slider", { name: "The number of guests" }), "ArrowRight", 60);
  await expect(plate).toContainText("√80 = 8.94");
});

test("without a standstill the walk comes back", async ({ page }) => {
  const plate = await plateOf(page, "stationary-phase.thirteen-metres");
  await expect(plate).toContainText("The leading part of the formula has the size 0.886.");
  await plate.getByRole("button", { name: "t", exact: true }).click();
  await press(page, plate.getByRole("slider", { name: "The large number" }), "ArrowRight", 46);
  await expect(plate).toContainText("From start to end: 2.00 · 10⁻⁷");
});

test("who turns by the compass escapes", async ({ page }) => {
  const plate = await plateOf(page, "van-der-corput.wheel-to-the-left");
  const rate = plate.getByRole("slider", { name: "The rate of turning when heading west, rounded" });
  await press(page, rate, "ArrowRight", 5);
  await expect(plate).toContainText("Now about 4.19 from the start");
  await plate.getByRole("button", { name: "at a rate that never falls" }).click();
  await expect(plate).toContainText("The largest distance on the way was about 1.55.");
});

test("on the right circle hardly anything cancels", async ({ page }) => {
  const plate = await plateOf(page, "saddle.twenty-steps-home");
  await press(page, plate.getByRole("slider", { name: "The radius" }), "ArrowLeft", 8);
  await expect(plate).toContainText("The average is 0.1687, and the largest value is 1.000.");
});

test("the two places of standstill meet at the border", async ({ page }) => {
  const plate = await plateOf(page, "airy.inside-the-rainbow");
  await expect(plate).toContainText("It stands still at two places");
  await press(page, plate.getByRole("slider", { name: "The place, in tenths" }), "ArrowRight", 30);
  await expect(plate).toContainText("Ai(0.0) = 0.3550");
  await expect(plate).toContainText("The two places have met.");
});

test("a slow hand doubles the energy, a blow need not", async ({ page }) => {
  const plate = await plateOf(page, "liouville-green.turning-the-peg");
  await expect(plate).toContainText("The energy at the end is 1.995 times as large.");
  await plate.getByRole("button", { name: "at one blow" }).click();
  await expect(plate).not.toContainText("is 1.995 times");
});
