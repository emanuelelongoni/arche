import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("a pattern put together: its kind, the impossible case, and the pin in another centre", async ({ page }) => {
  await open(page, "/read/dev.grp.crystal.seventeen.footprints");
  const plate = page.locator(".plate").filter({ hasText: "Put a pattern together" });
  const press = (name: string) => plate.getByRole("button", { name, exact: true }).click();
  await expect(plate).toContainText("This is p4g.");
  await press("to itself");
  await expect(plate).toContainText("This is p4m.");
  await press("halves");
  await expect(plate).toContainText("This is pmm.");
  await press("half the second");
  await expect(plate).toContainText("There are mirrors in one direction, and only glides in the other.");
  await press("rhombuses");
  await press("half the first shift");
  await expect(plate).toContainText("There is no such pattern.");
  await press("half of both");
  await expect(plate).toContainText("A shift of the origin carries one group of motions to the other.");
});
