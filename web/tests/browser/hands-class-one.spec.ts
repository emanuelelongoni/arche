import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("a prime keeps its place on the page, one shape makes j an integer, and the six places are found", async ({ page }) => {
  await open(page, "/read/dev.nt.class-one.nine.five-places");
  const plate = (i: number) => page.locator(".plate").nth(i);
  const [shapes, numbers, places] = [plate(0), plate(1), plate(2)];
  await expect(numbers).toContainText("3 shapes, and this j is no integer.");

  const p = shapes.getByRole("slider", { name: "The prime p" });
  await p.focus();
  for (let i = 0; i < 2; i++) await page.keyboard.press("ArrowRight");
  await expect(shapes).toContainText("Only one shape.");
  await expect(numbers).toContainText("One shape, and j is an integer.");
  await expect(numbers).toContainText("−884 736 000.000");
  await page.keyboard.press("ArrowRight");
  await shapes.getByRole("slider", { name: "The shape" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(shapes).toContainText("This one cannot be got from the ring by turning and stretching.");
  await expect(numbers).toContainText("and shape 2 of 5");

  await expect(places).toContainText("The sum is 57.");
  await places.getByRole("slider", { name: "The integers a and b" }).focus();
  await page.keyboard.press("ArrowRight");
  for (let i = 0; i < 2; i++) await page.keyboard.press("ArrowDown");
  await expect(places).toContainText("Here sits √−19.");
  await expect(places).toContainText("Found so far: 1 of 6.");
  await places.getByRole("button", { name: "a near miss" }).click();
  await expect(places).toContainText("The sum is 2. It must be 0.");
  await places.getByRole("button", { name: "show all six" }).click();
  await expect(places).toContainText("All six are marked.");
});
