import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("a plan for three people: the open game does not care, the old one does", async ({ page }) => {
  await open(page, "/read/dev.grp.permutations.best-plan.open-boxes");
  const plate = page.locator(".plate", { has: page.locator(".og-table") });
  await expect(plate).toHaveCount(1);
  await expect(plate).toContainText("With closed ones, never.");
  await plate.getByRole("button", { name: "follow the slips" }).click();
  await expect(plate).toContainText("With closed ones, four times too.");
  await expect(plate).toContainText("Only six of the 1728 plans of this form are as good.");
  // Person 1 goes to box 3 after the slip 2: with closed boxes the arrangement 2, 1, 3 is lost.
  await plate.getByRole("group", { name: "Second box of person 1 after the slip 2" }).getByRole("button", { name: "3" }).click();
  await expect(plate).toContainText("With open boxes your plan wins four times out of six.");
  await expect(plate).not.toContainText("four times too");
});
