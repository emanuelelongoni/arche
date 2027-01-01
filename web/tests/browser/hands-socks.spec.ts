import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("socks are taken and swapped, and the sentence says how many names the set needs", async ({ page }) => {
  await open(page, "/read/dev.set.choice.symmetry.finitely-many-names");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Name a sock of each of the pairs 1 and 5.");
  await plate.getByRole("button", { name: "Swap pair 4" }).click();
  await expect(plate).toContainText("It is still the same set.");
  await plate.getByRole("button", { name: "Swap pair 1" }).click();
  await expect(plate).toContainText("This is another set");
  await expect(plate.getByRole("button", { name: "The lower sock of pair 1" })).toHaveAttribute("aria-pressed", "true");

  const upper = plate.getByRole("button", { name: "The upper sock of pair 1" });
  await upper.focus();
  await page.keyboard.press("Enter");
  await expect(plate).toContainText("Name a sock of pair 5.");
  await plate.getByRole("button", { name: "one from each pair" }).click();
  await expect(plate).toContainText("No finite number of names is enough.");
  await plate.getByRole("button", { name: "all socks" }).click();
  await expect(plate).toContainText("No name is needed.");
});
