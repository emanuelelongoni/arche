import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("random tilings: the triangle for a point, and a tiling drawn by lot", async ({ page }) => {
  await open(page, "/read/dev.comb.lozenges.triangle.no-one-arranged");
  const [triangle, lot] = [page.locator(".plate").nth(1), page.locator(".plate").nth(2)];

  await expect(triangle).toContainText("Of 1000 lozenges near this point");
  const point = page.getByRole("slider", { name: "Point in the hexagon" });
  await point.focus();
  for (let i = 0; i < 12; i++) await page.keyboard.press("ArrowUp");
  await expect(triangle).toContainText("greater than the sum of the other two");
  await expect(triangle).toContainText("are upright.");
  await expect(triangle.locator(".loz-seen--out").first()).toBeVisible();

  await expect(lot).toContainText("A number of tilings with 49 digits");
  const before = await lot.locator("path").first().getAttribute("d");
  await lot.getByRole("button", { name: "Draw another one" }).click();
  expect(await lot.locator("path").first().getAttribute("d")).not.toBe(before);
  for (const name of ["a", "b", "c"]) {
    await page.getByRole("slider", { name, exact: true }).focus();
    for (let i = 0; i < 11; i++) await page.keyboard.press("ArrowLeft");
  }
  await expect(lot).toContainText("2 tilings");
  await expect(lot).toContainText("too small to show anything");
});
