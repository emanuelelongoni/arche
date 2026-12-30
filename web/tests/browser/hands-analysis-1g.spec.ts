import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const plate = (page: Page, slider: string) => page.locator(".plate", { has: page.getByRole("slider", { name: slider, exact: true }) });
const pull = async (at: ReturnType<typeof plate>, name: string, key: string, times = 1) => {
  await at.getByRole("slider", { name, exact: true }).focus();
  for (let i = 0; i < times; i++) await at.page().keyboard.press(key);
};

test("half a stick: the price of the cuts, and the way into the dust", async ({ page }) => {
  await open(page, "/read/dev.ana.length.dust.half-a-stick");
  const price = plate(page, "The number of steps");
  await expect(price).toContainText("Together 0.625.");
  await price.getByRole("button", { name: "cover the cuts" }).click();
  await pull(price, "The number of steps", "ArrowRight", 3);
  await expect(price).toContainText("Together 1.");
  const into = page.locator(".plate", { has: page.getByRole("button", { name: "Into the left stick" }) });
  await expect(into).toContainText("1/2 of this stick is dust, that is 50.0 per cent.");
  await into.getByRole("button", { name: "Into the left stick" }).click();
  await into.getByRole("button", { name: "Into the right stick" }).click();
  await expect(into).toContainText("4/5 of this stick is dust, that is 80.0 per cent.");
  for (let k = 0; k < 5; k++) await into.getByRole("button", { name: "Into the left stick" }).click();
  await expect(into).toContainText("the stick has the length 129/32768, that is about 0.00394. The next cut takes 1/258 of it, that is about 0.39 per cent.");
  await into.getByRole("button", { name: "always a third" }).click();
  await expect(into).toContainText("No part of its length is dust.");
});

test("doubling for ever: eight digits, two weights, three methods", async ({ page }) => {
  await open(page, "/read/dev.ana.tauberian.methods.doubling-for-ever");
  const digits = page.locator(".plate", { has: page.getByRole("button", { name: "Add 1" }) });
  await digits.getByRole("button", { name: "All digits 1" }).click();
  await expect(digits).toContainText("The machine reads −1.");
  await digits.getByRole("button", { name: "Add 1" }).click();
  await expect(digits).toContainText("The machine reads 0.");
  const two = plate(page, "The first weight, in sixths");
  await expect(two).toContainText("They run away.");
  await pull(two, "The first weight, in sixths", "ArrowRight", 6);
  await expect(two).toContainText("Always −1");
  const three = plate(page, "The number z, in halves");
  await pull(three, "The number z, in halves", "ArrowLeft", 2);
  await expect(three).toContainText("The averages do not find it.");
  await three.getByRole("button", { name: "the hump that walks" }).click();
  await expect(three).toContainText("The hump goes there.");
});
