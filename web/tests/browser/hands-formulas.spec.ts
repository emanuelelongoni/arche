import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("t is pulled round a cross, two roots change places, and the formula needs sixteen pieces", async ({ page }) => {
  await open(page, "/read/dev.fld.formula.solvable.home-again");
  const [first, second] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await expect(first).toContainText("root 1 stands where root 2 began and root 2 stands where root 1 began");
  await first.getByRole("button", { name: "begin again" }).click();
  await expect(first).toContainText("Everything is at its beginning.");

  const t = first.getByRole("slider", { name: "The coefficient t" });
  const go = async (key: string, times: number) => {
    await t.focus();
    for (let i = 0; i < times; i++) await page.keyboard.press(key);
  };
  await go("ArrowRight", 9);
  await expect(first).toContainText("Not through a cross.");
  await go("ArrowLeft", 7);
  await expect(first).toContainText("Everything is home.");
  await go("ArrowDown", 4);
  await expect(first).toContainText("t is under way.");
  await go("ArrowRight", 11);
  await go("ArrowUp", 8);
  await go("ArrowLeft", 11);
  await go("ArrowDown", 4);
  await expect(first).toContainText("t is back at 0, but root 1 stands where root 2 began");
  await expect(second).toContainText("Not home: A, C, D.");

  await second.getByRole("button", { name: "alpha backwards, round 4" }).click();
  await second.getByRole("button", { name: "four pieces" }).click();
  await expect(second).toContainText("Not home: D. And root 1 stands where root 3 began");
  await second.getByRole("button", { name: "begin again" }).click();
  await second.getByRole("button", { name: "sixteen pieces" }).click();
  await expect(second).toContainText("The whole formula is home. But root 1 stands where root 4 began");
});
