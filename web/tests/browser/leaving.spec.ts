import { expect, test } from "@playwright/test";

// A picture that watches its own size hears once more when it is taken off the page. React has let go
// of its elements by then, and may come to the clean-up only after that, as Safari often does. Here
// React's own messages arrive late, so that it always does.
for (const [from, link] of [
  ["/day/2026-12-31", "Archē, to the front page"],
  ["/views/is-a-case-of", "Archē, to the front page"],
  ["/views/throws-light-on", "Reference"],
]) {
  test(`nothing breaks when a reader leaves ${from}`, async ({ page }) => {
    const broken: string[] = [];
    page.on("pageerror", (e) => broken.push(e.message));
    await page.addInitScript(() => {
      const post = MessagePort.prototype.postMessage;
      MessagePort.prototype.postMessage = function (...words: unknown[]) {
        setTimeout(() => post.apply(this, words as Parameters<typeof post>), (window as { late?: boolean }).late ? 150 : 0);
      };
    });
    await page.goto(from);
    const picture = page.locator("main canvas").first();
    await expect(picture).toBeVisible();
    await expect.poll(() => picture.evaluate((c: HTMLCanvasElement) => c.width)).toBeGreaterThan(300);
    const old = (await picture.elementHandle())!;
    await page.evaluate(() => Object.assign(window, { late: true }));
    await page.getByRole("link", { name: link, exact: true }).first().click();
    await expect.poll(() => old.evaluate((c) => c.isConnected)).toBe(false);
    await page.waitForTimeout(500);
    expect(broken).toEqual([]);
  });
}
