import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const plate = (page: Page, slider: string) => page.locator(".plate", { has: page.getByRole("slider", { name: slider, exact: true }) });
const pull = async (at: ReturnType<typeof plate>, name: string, key: string, times = 1) => {
  await at.getByRole("slider", { name, exact: true }).focus();
  for (let i = 0; i < times; i++) await at.page().keyboard.press(key);
};

test("two cameras: a hunt through halves, a corner and a bend, and the lead", async ({ page }) => {
  await open(page, "/read/dev.ana.deriv.mean-value.two-cameras");
  const hunt = page.locator(".plate", { hasText: "Hunt for a moment" });
  const [first, second] = ["First half", "Second half"].map((name) => hunt.getByRole("button", { name }));
  await expect(hunt).toContainText("150 kilometres an hour on average");
  await first.click();
  await expect(hunt).toContainText("Slower than 150. So the other half was faster than 150.");
  await first.click();
  await expect(hunt).toContainText("Still slower than 150.");
  await hunt.getByRole("button", { name: "One step back" }).click();
  await hunt.getByRole("button", { name: "One step back" }).click();
  await second.click();
  await expect(hunt).toContainText("168 kilometres an hour on average");
  for (let i = 0; i < 11; i++) await first.click();
  await expect(hunt).toContainText("The averages hardly change any more");
  await expect(first).toBeDisabled();
  await hunt.getByRole("button", { name: "a needle that jumps" }).click();
  for (const half of [first, second, first, second]) await half.click();
  await expect(hunt).toContainText("150.0 → 135.0 → 150.0 → 135.0 → 150.0");
  await expect(hunt).toContainText("they never settle");

  const line = plate(page, "The slope of the line");
  await expect(line).toContainText("Will these two numbers go to 0");
  await pull(line, "How often the window was halved", "ArrowRight", 11);
  await expect(line).toContainText("A corner stays a corner.");
  await line.getByRole("button", { name: "another" }).click();
  await expect(line).toContainText("What looked like a corner was a bend.");
  await pull(line, "The slope of the line", "ArrowRight", 2);
  await expect(line).toContainText("Neither goes to 0.");
  await expect(line).toContainText("it goes to 0.50 on both sides");

  const car = plate(page, "The lead after 1 minute");
  await expect(car).toContainText("Twice the needle shows 150");
  await car.getByRole("button", { name: "the needle may jump" }).click();
  await expect(car).toContainText("You did it.");
  await pull(car, "The lead after 1 minute", "ArrowUp", 2);
  await expect(car).toContainText("the needle stands at 150.");
});
