import { expect, test, type Locator } from "@playwright/test";
import { open } from "./plates";

const press = (at: Locator, name: string) => at.getByRole("button", { name, exact: true }).click();
const key = async (at: Locator, name: string, k: string, times = 1) => {
  await at.getByRole("slider", { name, exact: true }).focus();
  for (let i = 0; i < times; i++) await at.page().keyboard.press(k);
};

test("three lamps: a light is matched, another one with a lamp carried across, then the map and a meter", async ({ page }) => {
  await open(page, "/read/dev.geo.between.hull.the-dog-is-home");
  const [match, carry, map, meter] = [0, 1, 2, 3].map((i) => page.locator(".plate").nth(i));
  await expect(match).toContainText("They differ most in red");
  await key(match, "The amount of A", "ArrowRight");
  await expect(match).toContainText("On the right, 2 parts A, 1 part B and 1 part C give the colour D.");
  await carry.getByRole("group", { name: "The side of A" }).getByRole("button", { name: "left" }).click();
  await key(carry, "The amount of B", "ArrowRight", 2);
  await key(carry, "The amount of C", "ArrowRight");
  await expect(carry).toContainText("4 parts D and 1 part A give the same colour as 3 parts B and 2 parts C.");
  await expect(map).toContainText("4 D + A = 3 B + 2 C");
  await key(map, "The light D", "ArrowLeft");
  await expect(map).toContainText("D is a mixture of B and C. It lies between them, and A is off.");
  await expect(map).toContainText("You have met 1 of the 8 ways");
  await expect(meter).toContainText("This meter proves nothing.");
  await key(meter, "The number for red", "ArrowLeft", 2);
  await key(meter, "The number for blue", "ArrowRight");
  await expect(meter).toContainText("Only C reads the same as T.");
});
