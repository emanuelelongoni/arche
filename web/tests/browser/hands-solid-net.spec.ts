import { expect, test } from "@playwright/test";
import { open } from "./plates";

const AT = "/read/dev.geo.quotient-surfaces.net.three-arms";

test("the net of a solid: another solid, another knot, by key and by hand, kept further down", async ({ page }) => {
  await open(page, AT);
  const [lines, orders] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await expect(lines).toContainText("7 lines in all, for 48 matrices.");
  await lines.getByRole("button", { name: "Icosahedron" }).click();
  await expect(lines).toContainText("8 lines in all, for 120 matrices.");
  const end = lines.getByRole("button", { name: "Line 1 of the arm for corners" });
  await end.focus();
  await page.keyboard.press("Enter");
  await expect(end).toHaveAttribute("aria-pressed", "true");
  await expect(lines).toContainText("a turn by 72°");
  // The same solid is met again below, and one form balances its net.
  const three = orders.getByRole("slider", { name: "Exponent of the form that is zero at corners" });
  await three.focus();
  await page.keyboard.press("ArrowLeft");
  await expect(orders).toContainText("The squares of all weights add up to 120");
  await page.keyboard.press("ArrowLeft");
  await expect(orders).toContainText("F is the constant 1.");
});

test("a product that changes under the matrices has no orders", async ({ page }) => {
  await open(page, AT);
  const orders = page.locator(".plate").nth(1);
  await orders.getByRole("slider", { name: "Exponent of the form that is zero at corners" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(orders).toContainText("F has degree 20.");
  await orders.getByRole("slider", { name: "Exponent of the form that is zero at middles of faces" }).focus();
  await page.keyboard.press("ArrowLeft");
  await expect(orders).toContainText("it is no function on the surface");
});
