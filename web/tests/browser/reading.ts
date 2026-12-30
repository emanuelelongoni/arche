import { expect, type Page } from "@playwright/test";

// The HTML arrives before Study records the visit. The writing layer is loaded
// separately, once the reading has its final height and the browser is idle.
export const visitRecorded = (page: Page) =>
  page.waitForFunction(() => JSON.parse(localStorage.getItem("arche-trail") ?? "[]")[0]?.href === location.pathname);
export const inkReady = (page: Page) => expect(page.locator(".layer__ink")).toBeAttached({ timeout: 20_000 });
