import { expect, test } from "@playwright/test";

test("the page of an inquiry ends with work to do alone, and what is written is kept", async ({ page }) => {
  await page.goto("/inquiry/fibres");
  const alone = page.locator("#alone");
  await expect(alone.locator(".write")).toHaveCount(3);
  await expect(alone.locator(".katex-error")).toHaveCount(0);

  const one = alone.locator(".write").last();
  const good = one.locator("details", { hasText: "What good work does" });
  await expect(good.locator("li").first()).toBeHidden();
  await good.locator("summary").click();
  await expect(good.locator("li").first()).toBeVisible();

  await one.getByText("Write your work").click();
  await one.locator(".cm-content").fill("I began with the turns of a square.");
  await expect(one.getByText("Kept as you write.")).toBeVisible();
  await page.reload();
  await one.getByText("Your work", { exact: true }).click();
  await expect(one.locator(".cm-content")).toContainText("I began with the turns of a square.");
});
