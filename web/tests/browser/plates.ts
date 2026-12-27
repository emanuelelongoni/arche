import { expect, type Page } from "@playwright/test";

/** Opens a page and waits until everything on it that can be taken in hand has come alive. */
export async function open(page: Page, at: string) {
  await page.goto(at);
  await expect(page.locator("[data-waits]")).toHaveCount(0);
}
