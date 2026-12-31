// As on the site and not as on this computer: the built pages under another name, where the counting is on.
// Vercel's own script is not here, so what it would send waits in `vaq` and can be read.
import { expect, test, type Page } from "@playwright/test";

const SITE = "http://reader.test:3177";
const READING = `${SITE}/read/dev.grp.cosets.lagrange.equal-cosets`;
test.use({ launchOptions: { args: ["--host-resolver-rules=MAP reader.test 127.0.0.1"] } });

type Event = { name: string; data: Record<string, string> };
const events = (page: Page) => page.evaluate(() => ((window as any).vaq ?? []).filter(([what]: [string]) => what === "event").map(([, e]: [string, unknown]) => e)) as Promise<Event[]>;
const named = async (page: Page, name: string) => (await events(page)).filter((e) => e.name === name);
/** As when the reader goes to another window. */
const hide = (page: Page) =>
  page.evaluate(() => {
    Object.defineProperty(document, "visibilityState", { value: "hidden", configurable: true });
    document.dispatchEvent(new Event("visibilitychange", { bubbles: true }));
  });
/** The part that watches has come. */
const watching = (page: Page) => page.waitForFunction(() => performance.getEntriesByType("largest-contentful-paint") && (window as any).va && document.readyState === "complete").then(() => page.waitForTimeout(1500));

test("a page says once how fast it was, in steps and with nothing else", async ({ page }) => {
  await page.goto(`${READING}?q=CANARY#CANARY`);
  await watching(page);
  await page.evaluate(() => {
    addEventListener("click", () => {
      const until = performance.now() + 320;
      while (performance.now() < until) { /* slow on purpose */ }
    }, { once: true });
  });
  await page.locator("main h1").first().click();
  await page.waitForTimeout(600);
  await hide(page);
  await hide(page);
  const said = await named(page, "page");
  expect(said).toHaveLength(1);
  expect(Object.keys(said[0].data).sort()).toEqual(["answer", "build", "from", "jumps", "shown", "slow", "touch"]);
  expect(said[0].data.from).toBe("read");
  for (const key of ["answer", "shown", "touch"]) expect(said[0].data[key]).toMatch(/^(<=|>)\d+ms$/);
  expect(said[0].data.jumps).toMatch(/^(<=|>)[\d.]+$/);
  expect(said[0].data.slow).toMatch(/^[a-z0-9]+\.[\w-]+$/);
  expect(await named(page, "failed")).toEqual([]);
  expect(JSON.stringify(await events(page))).not.toContain("CANARY");
});

test("what breaks is told once, by its kind and place; what a reader wrote and what is not ours is not", async ({ page }) => {
  await page.goto(READING);
  await watching(page);
  await page.evaluate(() => {
    const thrown = (stack: string) => Object.assign(new TypeError("CANARY"), { stack });
    const ours = `TypeError: CANARY\n    at f (${location.origin}/_next/static/chunks/abc.js:1:22)`;
    for (let i = 0; i < 3; i++) dispatchEvent(new ErrorEvent("error", { message: "CANARY", error: thrown(ours) }));
    dispatchEvent(new PromiseRejectionEvent("unhandledrejection", { promise: Promise.resolve(), reason: "CANARY" }));
    dispatchEvent(new ErrorEvent("error", { error: thrown("TypeError\n    at chrome-extension://CANARY/x.js:1:2") }));
    for (let i = 0; i < 40; i++) dispatchEvent(new ErrorEvent("error", { error: thrown(ours.replace(":22", `:${30 + i}`)) }));
  });
  const said = await named(page, "failed");
  expect(said[0].data).toMatchObject({ what: "TypeError", where: "chunks/abc.js:1:22" });
  expect(said).toHaveLength(5);
  expect(JSON.stringify(await events(page))).not.toContain("CANARY");
});

test("an error before the observer has loaded is told too, and so is work that cannot be kept", async ({ page }) => {
  await page.addInitScript(() => {
    const set = Storage.prototype.setItem;
    Storage.prototype.setItem = function (key, value) {
      if (key === "arche-next") throw new DOMException("CANARY", "QuotaExceededError");
      return set.call(this, key, value);
    };
    addEventListener("load", () => {
      dispatchEvent(new ErrorEvent("error", { error: Object.assign(new RangeError("CANARY"), { stack: `RangeError\n    at ${location.origin}/_next/static/chunks/early.js:1:1` }) }));
    });
  });
  await page.goto(`${SITE}/next`);
  await page.getByLabel("How far in Groups").selectOption("1");
  await page.getByRole("button", { name: "Begin", exact: true }).click();
  await expect.poll(async () => (await named(page, "failed")).map((e) => [e.data.what, e.data.where].join(" ")).sort(), { timeout: 10_000 }).toEqual(["RangeError chunks/early.js:1:1", "progress failed"]);
  expect(JSON.stringify(await events(page))).not.toContain("CANARY");
});

for (const path of ["/library?q=CANARY#CANARY", "/board/CANARY"])
  test(`the address of ${path} is cleaned even if an error is the first thing told`, async ({ page }) => {
    // As soon as our first script listens, and so before the count of visits has come.
    await page.addInitScript(() => {
      const listen = window.addEventListener;
      window.addEventListener = function (this: Window, ...on: any[]) {
        listen.apply(window, on as never);
        if (on[0] !== "unhandledrejection") return;
        window.addEventListener = listen;
        dispatchEvent(new ErrorEvent("error", { error: Object.assign(new RangeError("CANARY"), { stack: `RangeError\n    at ${location.origin}/_next/static/chunks/early.js:1:1` }) }));
      } as never;
    });
    await page.goto(SITE + path);
    await expect.poll(async () => (await named(page, "failed")).length).toBe(1);
    // Vercel's script goes through what waits in order, and gives each event the address of the page.
    const sent = await page.evaluate(() => {
      let clean = (e: { url: string }) => e;
      const urls: string[] = [];
      for (const [what, e] of (window as any).vaq) {
        if (what === "beforeSend") clean = e;
        else if (what === "event") urls.push(clean({ url: location.href }).url);
      }
      return urls;
    });
    expect(sent.length).toBeGreaterThan(0);
    expect(sent.join()).not.toContain("CANARY");
  });

for (const [name, signal] of [["Global Privacy Control", "globalPrivacyControl"], ["Do Not Track", "doNotTrack"]] as const)
  test(`with ${name} nothing is counted, and nothing more is fetched`, async ({ page }) => {
    await page.addInitScript((s) => Object.defineProperty(Navigator.prototype, s, { get: () => (s === "doNotTrack" ? "1" : true) }), signal);
    const asked: string[] = [];
    page.on("request", (r) => asked.push(r.url()));
    await page.goto(READING);
    await page.waitForLoadState("load");
    await page.waitForTimeout(2500);
    await hide(page);
    expect(await page.evaluate(() => "va" in window || "vaq" in window)).toBe(false);
    expect(asked.filter((u) => u.includes("_vercel"))).toEqual([]);
  });
