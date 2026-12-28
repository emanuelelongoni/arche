import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("two means: a wind loses far out in the plane, and a hill gets its prices", async ({ page }) => {
  await open(page, "/read/dev.prob.statistics.two-means.flat-hills");
  const [wind, hill] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await expect(wind).toContainText("It loses from the distance");
  await expect(hill).toContainText("There are cheaper hills in all three.");
  await hill.getByRole("button", { name: "equal steps" }).click();
  await expect(hill).toContainText("Hardly any is cheaper in the plane.");
  await hill.getByRole("button", { name: "even slope" }).click();
  await expect(hill).toContainText("on the line");
  const grip = hill.getByRole("slider", { name: "Height at the distance 2", exact: true });
  await grip.focus();
  for (let i = 0; i < 60; i++) await page.keyboard.press("ArrowUp");
  await expect(grip).toHaveAttribute("aria-valuenow", "100");
});
