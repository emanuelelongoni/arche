import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("a calculation is done twice, and what gives 0 from 0 becomes zero", async ({ page }) => {
  await open(page, "/read/dev.ring.quotient.kill.what-else-is-zero");
  const plate = page.locator(".plate").first();
  const press = (name: string) => plate.getByRole("button", { name, exact: true }).click();
  await expect(plate).toContainText("So 1 + 2i must become zero.");
  await press("Subtract x");
  await press("Subtract x");
  await expect(plate).toContainText("So 5 must become zero.");
  await press("New calculation");
  await expect(plate).toContainText("No step has been taken.");
  await press("Add 1");
  await expect(plate).toContainText("this calculation says nothing");
  await press("Add x");
  await expect(plate).toContainText("So −1 + i and 1 become equal.");
  // With i = 0 one reaches 1, and everything is gone.
  const n = plate.getByRole("slider");
  await n.press("ArrowLeft");
  await n.press("ArrowLeft");
  for (const name of ["Subtract x", "Multiply by i"]) await press(name);
  await expect(plate).toContainText("So 1 must become zero, and with it every number");
  // The edge of the picture, and the longest calculation.
  await n.press("ArrowRight");
  await n.press("ArrowRight");
  await n.press("ArrowRight");
  for (let k = 0; k < 4; k++) await press("Add x");
  await expect(plate).toContainText("This step leads out of the picture.");
  await press("New calculation");
  for (let k = 0; k < 15; k++) await press("Multiply by i");
  await expect(plate).toContainText("This is long enough.");
});
