import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const plate = (page: Page, slider: string) => page.locator(".plate", { has: page.getByRole("slider", { name: slider, exact: true }) });
const pull = async (at: ReturnType<typeof plate>, name: string, key: string, times = 1) => {
  await at.getByRole("slider", { name, exact: true }).focus();
  for (let i = 0; i < times; i++) await at.page().keyboard.press(key);
};

test("the wandering centre: the error turns, never grows, or is 0, and the polynomials arrive or not", async ({ page }) => {
  await open(page, "/read/dev.ana.deriv.taylor.wandering-centre");
  const walk = plate(page, "The centre t");
  await expect(walk).toContainText("At 1.57 the next derivative changes its sign");
  await pull(walk, "The centre t", "ArrowRight", 14);
  await expect(walk).toContainText("With the centre at 2.60 the polynomial gives 0.516 at 2.6.");
  await walk.getByRole("button", { name: "eˣ" }).click();
  await expect(walk).toContainText("So the size of the error never grows.");
  await walk.getByRole("button", { name: "x³/3 − x" }).click();
  await pull(walk, "The degree of the polynomial", "ArrowRight");
  await expect(walk).toContainText("The error is 0 on the whole way.");
  await pull(walk, "Your place x", "ArrowLeft", 26);
  await expect(walk).toContainText("Your place is the start itself");
  const more = plate(page, "The place x");
  await expect(more).toContainText("surely at most 2.0250");
  await pull(more, "The degree at the centre 0", "ArrowRight", 27);
  await expect(more).toContainText("surely less than 10");
  await more.getByRole("button", { name: "1/(1 + x²)" }).click();
  await expect(more).toContainText("The polynomials run away");
  await pull(more, "The place x", "ArrowLeft", 20);
  await expect(more).toContainText("The size of the error is 0.5, for every degree.");
  await more.getByRole("button", { name: "e^(−1/x²)" }).click();
  await expect(more).toContainText("It is the whole value.");
});
