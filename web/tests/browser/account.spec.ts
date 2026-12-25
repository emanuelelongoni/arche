import { expect, test, type Browser, type Page } from "@playwright/test";

const READING = "/read/dev.grp.cosets.lagrange.equal-cosets";

/** A device of its own: its own cookies and its own storage. */
const device = async (browser: Browser) => {
  const page = await (await browser.newContext()).newPage();
  page.on("pageerror", (e) => {
    throw e;
  });
  return page;
};
async function signIn(page: Page, who: string) {
  await page.goto("/account");
  await page.getByLabel("Your email address").fill(`${who}@example.org`);
  await page.getByRole("button", { name: "Send me a code" }).click();
  await page.getByLabel(/The code we sent/).fill("123456");
  await page.getByRole("button", { name: "Sign in" }).click();
  await expect(page.getByText(`You are signed in as ${who}@example.org`)).toBeVisible();
}
/** Whether everything is in the account, as the desk or the account page says. */
const same = (page: Page) => expect(page.locator(".standing")).toHaveAttribute("data-state", "same");
const settled = async (page: Page) => (await page.goto("/desk"), await same(page));
async function write(page: Page, y: number) {
  await expect(page.locator(".layer__ink")).toBeAttached();
  const cdp = await page.context().newCDPSession(page);
  for (let i = 0; i <= 12; i++)
    await cdp.send("Input.dispatchMouseEvent", { type: i === 0 ? "mousePressed" : i === 12 ? "mouseReleased" : "mouseMoved", x: 300 + 12 * i, y, button: "left", buttons: i === 12 ? 0 : 1, pointerType: "pen", force: 0.5, clickCount: 1 });
}
const drawn = (page: Page) => page.locator(".layer__ink g path");
/** As when a window comes back into view. */
const look = (page: Page) => page.evaluate(() => void dispatchEvent(new Event("focus")));
const board = async (page: Page) => {
  await page.goto("/desk");
  await page.getByRole("button", { name: "New whiteboard" }).click();
  await page.waitForURL("**/board/*");
};

test("a wrong code is refused, and nobody is signed in", async ({ page }) => {
  await page.goto("/account");
  await page.getByLabel("Your email address").fill("wrong@example.org");
  await page.getByRole("button", { name: "Send me a code" }).click();
  await page.getByLabel(/The code we sent/).fill("000000");
  await page.getByRole("button", { name: "Sign in" }).click();
  await expect(page.getByText("That code is not right.")).toBeVisible();
  // The page may be dropped while the reader is in their mail.
  await page.reload();
  await expect(page.getByLabel(/The code we sent to wrong@example.org/)).toBeVisible();
});

test("the account answers nobody else", async ({ page, request }) => {
  expect((await request.post("/api/papers", { data: "x" })).status()).toBe(401);
  expect((await request.delete("/api/papers?reader=user-anna")).status()).toBe(401);
  await signIn(page, "closed");
  const ask = (reader: string) =>
    page.evaluate(async (reader) => {
      const body = await new Response(new Blob([JSON.stringify({ reader, form: 1, since: 0, send: [] })]).stream().pipeThrough(new CompressionStream("gzip"))).blob();
      return (await fetch("/api/papers", { method: "POST", body })).status;
    }, reader);
  expect(await ask("user-closed")).toBe(200);
  expect(await ask("user-anna")).toBe(409);
});

test("a page written on one device appears on another, also while it is open there, and what is rubbed out goes", async ({ browser }) => {
  const [pad, mac] = [await device(browser), await device(browser)];
  await signIn(pad, "two");
  await signIn(mac, "two");
  await pad.goto(READING);
  await write(pad, 400);
  await write(pad, 430);
  await settled(pad);
  await mac.goto(READING);
  await expect(drawn(mac)).toHaveCount(2);
  // Both write on it now, each without having seen the other's.
  await pad.goto(READING);
  await expect(drawn(pad)).toHaveCount(2);
  await write(mac, 460);
  await write(pad, 490);
  await expect(async () => {
    await look(mac);
    await look(pad);
    await expect(drawn(mac)).toHaveCount(4, { timeout: 500 });
    await expect(drawn(pad)).toHaveCount(4, { timeout: 500 });
  }).toPass();
  // Undo takes back what was written here, not what came from there.
  await pad.getByRole("button", { name: "Write on this page" }).click();
  await pad.getByRole("button", { name: "Undo" }).click();
  await expect(drawn(pad)).toHaveCount(3);
  await expect(async () => {
    await look(mac);
    await expect(drawn(mac)).toHaveCount(3, { timeout: 500 });
  }).toPass();
  await expect(pad.getByRole("button", { name: "Undo" })).toBeDisabled();
  await expect(drawn(pad)).toHaveCount(3);
});

test("without a connection writing goes on, and arrives later", async ({ browser }) => {
  const [pad, mac] = [await device(browser), await device(browser)];
  await signIn(pad, "away");
  await board(pad);
  await pad.context().setOffline(true);
  await write(pad, 400);
  await expect(drawn(pad)).toHaveCount(1);
  await pad.waitForTimeout(2500);
  await pad.context().setOffline(false);
  await settled(pad);
  await signIn(mac, "away");
  await settled(mac);
  await mac.locator(".boards__face").click();
  await expect(drawn(mac)).toHaveCount(1);
});

test("what was written before signing in is offered, moved, and then only in the account", async ({ browser }) => {
  const [page, other] = [await device(browser), await device(browser)];
  await board(page);
  await write(page, 400);
  await expect(drawn(page)).toHaveCount(1);
  await signIn(page, "before");
  await expect(page.getByText("This browser also holds 1 whiteboard")).toBeVisible();
  await page.getByRole("button", { name: "Move it into my account" }).click();
  await expect(page.getByText("It is in your account now.")).toBeVisible();
  await settled(page);
  await expect(page.locator(".boards__face")).toHaveCount(1);
  await expect(page.locator(".before")).toHaveCount(0);
  await signIn(other, "before");
  await settled(other);
  await expect(other.locator(".boards__face")).toHaveCount(1);
});

test("signing out leaves nothing behind, and another reader sees nothing of it", async ({ browser }) => {
  const page = await device(browser);
  await signIn(page, "first");
  await board(page);
  await write(page, 400);
  await page.goto("/account");
  await page.getByRole("button", { name: "Sign out" }).click();
  await expect(page.getByLabel("Your email address")).toBeVisible();
  await expect.poll(() => page.evaluate(async () => (await indexedDB.databases()).map((d) => d.name).filter((n) => n !== "arche-study"))).toEqual([]);
  await page.goto("/desk");
  await expect(page.locator(".boards__face")).toHaveCount(0);
  await signIn(page, "second");
  await settled(page);
  await expect(page.locator(".boards__face")).toHaveCount(0);
  await page.goto("/account");
  await page.getByRole("button", { name: "Sign out" }).click();
  await expect(page.getByLabel("Your email address")).toBeVisible();
  await signIn(page, "first");
  await settled(page);
  await expect(page.locator(".boards__face")).toHaveCount(1);
});

test("a whiteboard thrown away goes everywhere, and deleting everything empties every device", async ({ browser }) => {
  const [pad, mac] = [await device(browser), await device(browser)];
  await signIn(pad, "gone");
  for (let i = 0; i < 3; i++) await board(pad);
  await settled(pad);
  await signIn(mac, "gone");
  await settled(mac);
  await expect(mac.locator(".boards__face")).toHaveCount(3);
  await pad.getByRole("button", { name: "Throw away" }).first().click();
  await pad.getByRole("button", { name: "Throw away for good" }).click();
  await expect(pad.locator(".boards__face")).toHaveCount(2);
  await expect(async () => {
    await look(mac);
    await expect(mac.locator(".boards__face")).toHaveCount(2, { timeout: 500 });
  }).toPass();
  await pad.goto("/account");
  await pad.getByRole("button", { name: "Delete everything I have written" }).click();
  await pad.getByRole("button", { name: "Delete all of it for good" }).click();
  // The page loads itself again once the account is empty. Leaving before that would cross with it.
  await expect(pad.getByRole("button", { name: "Delete all of it for good" })).toHaveCount(0);
  await expect(async () => {
    await look(mac);
    await expect(mac.locator(".boards__face")).toHaveCount(0, { timeout: 500 });
  }).toPass();
  await settled(pad);
  await expect(pad.locator(".boards__face")).toHaveCount(0);
});

test("answers to exercises are the same on every device, and leave with their reader", async ({ browser }) => {
  const [pad, mac] = [await device(browser), await device(browser)];
  const pile = (page: Page) => page.locator(".pile", { hasText: "Cosets by hand" });
  const full = (page: Page) => expect(pile(page).locator(".pile__dots [data-done]"));
  const showOne = (page: Page) => pile(page).getByRole("button", { name: "Show me", exact: true }).click();
  // Answered before signing in: it is offered, and moved only then.
  await pad.goto(READING);
  await showOne(pad);
  await full(pad).toHaveCount(1);
  await signIn(pad, "drills");
  await expect(pad.getByText("This browser also holds your answers to exercises")).toBeVisible();
  await pad.goto(READING);
  await full(pad).toHaveCount(0);
  await pad.goto("/account");
  await pad.getByRole("button", { name: "Move it into my account" }).click();
  await expect(pad.getByText("It is in your account now.")).toBeVisible();
  await settled(pad);
  // There on the other device, also on a page that is open already.
  await signIn(mac, "drills");
  await mac.goto(READING);
  await full(mac).toHaveCount(1);
  await pad.goto(READING);
  await full(pad).toHaveCount(1);
  await showOne(pad);
  await full(pad).toHaveCount(2);
  await expect(async () => {
    await look(mac);
    await full(mac).toHaveCount(2, { timeout: 500 });
  }).toPass();
  // Signing out leaves nothing of it here.
  await mac.goto("/account");
  await mac.getByRole("button", { name: "Sign out" }).click();
  await expect(mac.getByLabel("Your email address")).toBeVisible();
  expect(await mac.evaluate(() => Object.keys(localStorage).filter((k) => /^arche-(drills|next)/.test(k)))).toEqual([]);
  await mac.goto(READING);
  await full(mac).toHaveCount(0);
  await signIn(mac, "drills");
  await mac.goto(READING);
  await full(mac).toHaveCount(2);
  // Deleting everything reaches the other device, and nothing there brings it back.
  await pad.goto("/account");
  await pad.getByRole("button", { name: "Delete everything I have written" }).click();
  await pad.getByRole("button", { name: "Delete all of it for good" }).click();
  // The page loads itself again once the account is empty. Leaving before that would cross with it.
  await expect(pad.getByRole("button", { name: "Delete all of it for good" })).toHaveCount(0);
  await expect(pad.getByRole("button", { name: "Delete everything I have written" })).toBeVisible();
  await settled(mac);
  await mac.goto(READING);
  await full(mac).toHaveCount(0);
  await settled(mac);
  await settled(pad);
  await pad.goto(READING);
  await full(pad).toHaveCount(0);
});
