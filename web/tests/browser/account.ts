// What the tests of accounts share.
import { expect, type Browser, type Page } from "@playwright/test";
import { inkReady } from "./reading";

/** A device of its own: its own cookies and its own storage. */
export const device = async (browser: Browser) => {
  const page = await (await browser.newContext()).newPage();
  page.on("pageerror", (e) => {
    throw e;
  });
  return page;
};
export async function signIn(page: Page, who: string) {
  await page.goto("/account");
  await page.getByLabel("Your email address").fill(`${who}@example.org`);
  await page.getByRole("button", { name: "Send me a code" }).click();
  await page.getByLabel(/The code we sent/).fill("123456");
  await page.getByRole("button", { name: "Sign in" }).click();
  await expect(page.getByText(`You are signed in as ${who}@example.org`)).toBeVisible();
}
/** Whether everything is in the account, as the desk or the account page says. */
export const same = (page: Page) => expect(page.locator(".standing")).toHaveAttribute("data-state", "same", { timeout: 15_000 });
export const settled = async (page: Page) => (await page.goto("/desk"), await same(page));
export async function write(page: Page, y: number) {
  await inkReady(page);
  const cdp = await page.context().newCDPSession(page);
  for (let i = 0; i <= 12; i++)
    await cdp.send("Input.dispatchMouseEvent", { type: i === 0 ? "mousePressed" : i === 12 ? "mouseReleased" : "mouseMoved", x: 300 + 12 * i, y, button: "left", buttons: i === 12 ? 0 : 1, pointerType: "pen", force: 0.5, clickCount: 1 });
}
export const drawn = (page: Page) => page.locator(".layer__ink g path");
/** As when a window comes back into view. */
export const look = (page: Page) => page.evaluate(() => void dispatchEvent(new Event("focus")));
export const board = async (page: Page) => {
  await page.goto("/desk");
  await page.getByRole("button", { name: "New whiteboard" }).click();
  await page.waitForURL("**/board/*");
};
