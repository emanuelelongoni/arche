import { expect, test, type Locator, type Page } from "@playwright/test";
import { open } from "./plates";

const press = async (page: Page, at: Locator, key: string, n: number) => {
  await at.focus();
  for (let i = 0; i < n; i++) await page.keyboard.press(key);
};
const plateOf = async (page: Page, id: string) => {
  await open(page, "/read/dev.ana." + id);
  return page.locator(".plate").first();
};

test("a pear at 3.75 leaves nobody a gain", async ({ page }) => {
  const plate = await plateOf(page, "measure.hahn-banach.price-of-a-pear");
  await expect(plate).toContainText("Somebody earns 0.30.");
  await press(page, plate.getByRole("slider", { name: "The price of a pear" }), "ArrowLeft", 3);
  await expect(plate).toContainText("With a single basket nobody earns.");
});

test("the button makes the cart arrive", async ({ page }) => {
  const plate = await plateOf(page, "duality.distance.cart-in-one-second");
  await expect(plate).toContainText("It does not arrive yet.");
  await plate.getByRole("button", { name: "Make it arrive" }).click();
  await expect(plate).toContainText("It arrives. The greatest force is about 5.21 newton.");
  await expect(plate).toContainText("After one second it is 1.000 metres further on, and its velocity is 0.00");
});

test("a long window does not help with the second lamp", async ({ page }) => {
  const plate = await plateOf(page, "duality.banach-limit.never-settles");
  await plate.getByRole("button", { name: "Twice as long" }).click();
  await expect(plate).toContainText("at least 0 and at most 16 of 16 seconds. This is 0.0 and 100.0 per cent.");
  await plate.getByRole("button", { name: "every other second" }).click();
  await expect(plate).toContainText("This is 50.0 and 50.0 per cent.");
});

test("only the weights 0 leave no list", async ({ page }) => {
  const plate = await plateOf(page, "duality.separation.last-entry");
  for (const [i, n] of [[1, 1], [2, 2], [3, 4], [4, 8]]) {
    await expect(plate).toContainText("This good list gives −1.");
    await press(page, plate.getByRole("slider", { name: `Weight number ${i}` }), "ArrowLeft", n);
  }
  await expect(plate).toContainText("Now all weights are 0.");
});

test("the average of nine walls is nearer to grey than any wall", async ({ page }) => {
  const plate = await plateOf(page, "duality.mazur.fine-stripes");
  await press(page, plate.getByRole("slider", { name: "The day" }), "ArrowRight", 7);
  await expect(plate).toContainText("has the distance 1 / (2√9), about 0.167");
});

test("two of 64 rows are left after five steps", async ({ page }) => {
  const plate = await plateOf(page, "duality.alaoglu.one-question-at-a-time");
  await press(page, plate.getByRole("slider", { name: "The number of steps" }), "ArrowRight", 4);
  await expect(plate).toContainText("2 of the first 64 rows are left.");
});

test("a machine that answers too much still ends at a third", async ({ page }) => {
  const plate = await plateOf(page, "measure.open-mapping.half-and-half-again");
  await press(page, plate.getByRole("slider", { name: "The factor of the machine" }), "ArrowRight", 25);
  await press(page, plate.getByRole("slider", { name: "The number of questions" }), "ArrowRight", 11);
  await expect(plate).toContainText("The sum is 0.33325.");
});
