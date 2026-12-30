import { expect, test, type Page } from "@playwright/test";
import { drawn, look, signIn, write } from "./account";
import type { Operation, Outcome, Snapshot } from "../../lib/diagnostics/aggregate";

const reading = "/read/dev.grp.cosets.lagrange.equal-cosets";
const enable = (page: Page) => page.addInitScript(() => sessionStorage.setItem("arche:diagnostics", "local"));
const snapshot = (page: Page) => page.evaluate(() => window.__archeDiagnostics?.snapshot());
const seen = (data: Snapshot | undefined, op: Operation, outcome: Outcome) =>
  data?.cells.filter((c) => c.operation === op && c.outcome === outcome).reduce((n, c) => n + c.n, 0) ?? 0;
const waitFor = (page: Page, op: Operation, outcome: Outcome) =>
  expect.poll(async () => seen(await snapshot(page), op, outcome), { timeout: 10_000 }).toBeGreaterThan(0);

test("off by default, opt-in collects only local counts and leaves no transport", async ({ page, baseURL }) => {
  const unexpected: string[] = [];
  await page.route("**/*", (route) => {
    const req = route.request();
    const url = new URL(req.url());
    if (url.origin === baseURL && !url.pathname.startsWith("/_vercel") && req.method() === "GET") return route.continue();
    unexpected.push(req.resourceType());
    return route.abort();
  });
  await page.goto("/next?arche:diagnostics=local");
  await expect(page.getByLabel("How far in Groups")).toBeVisible();
  expect(await snapshot(page)).toBeUndefined();
  await enable(page);
  await page.goto("/next?CANARY-query#CANARY-fragment");
  await waitFor(page, "controls", "ok");
  await page.getByLabel("How far in Groups").selectOption("1");
  await page.evaluate(() => {
    dispatchEvent(new ErrorEvent("error", { message: "CANARY-stack", error: Error("CANARY-error") }));
    dispatchEvent(new PromiseRejectionEvent("unhandledrejection", { promise: Promise.resolve(), reason: "CANARY-prompt" }));
    document.documentElement.id = "__next_error__";
  });
  await waitFor(page, "boundary", "failed");
  const data = await page.evaluate(() => window.__archeDiagnostics!.finish());
  for (const op of ["readable", "controls"] as const) expect(seen(data, op, "ok")).toBe(1);
  for (const op of ["javascript", "rejection", "boundary", "session"] as const) expect(seen(data, op, "failed")).toBe(1);
  for (const op of ["LCP", "INP", "CLS"] as const) expect(data.cells.filter((c) => c.operation === op)).toHaveLength(1);
  expect(data.cells.every((c) => c.route === "next")).toBe(true);
  expect(JSON.stringify(data)).not.toContain("CANARY");
  expect(await snapshot(page)).toEqual(data);
  expect(unexpected).toEqual([]);
});

test("home and a reading distinguish text, study controls and unsupported vitals", async ({ page }) => {
  await enable(page);
  await page.addInitScript(() => Object.defineProperty(PerformanceObserver, "supportedEntryTypes", { value: [] }));
  for (const [path, name] of [["/", "home"], [reading, "reading"]]) {
    await page.goto(path);
    await waitFor(page, "readable", "ok");
    await waitFor(page, "controls", "ok");
    const data = await page.evaluate(() => window.__archeDiagnostics!.finish());
    expect(data.cells.every((c) => c.route === name)).toBe(true);
    for (const op of ["LCP", "INP", "CLS"] as const) expect(seen(data, op, "unsupported")).toBe(1);
    expect(seen(data, "session", "ok")).toBe(1);
  }
});

test("the planner shell cannot pass for a working planner", async ({ page }) => {
  await enable(page);
  const response = await page.goto("/way");
  await waitFor(page, "session", "start");
  if (response?.status() === 404) {
    // The planner is on a separate branch. Mirror just its open shadow surface on this build.
    await page.evaluate(() => {
      const host = document.createElement("div");
      document.body.append(host);
      host.attachShadow({ mode: "open" }).innerHTML = '<div class="way-root"><main id="main"><p class="wait">Fetching…</p></main></div>';
    });
    expect(seen(await snapshot(page), "readable", "ok")).toBe(0);
    await page.evaluate(() => {
      const root = Array.from(document.body.children).find((el) => el.shadowRoot?.querySelector(".way-root"))!.shadowRoot!;
      root.querySelector("main")!.innerHTML = '<section class="hero"><h1>Plan a journey</h1><button disabled>Choose</button></section>';
    });
    await waitFor(page, "readable", "ok");
    expect(seen(await snapshot(page), "controls", "ok")).toBe(0);
    await page.evaluate(() => {
      const root = Array.from(document.body.children).find((el) => el.shadowRoot?.querySelector(".way-root"))!.shadowRoot!;
      root.querySelector("button")!.disabled = false;
    });
  }
  await waitFor(page, "controls", "ok");
  expect((await snapshot(page))?.cells.find((c) => c.operation === "controls")?.route).toBe("way");
});

test("a broken observer or inaccessible flag cannot prevent study", async ({ page }) => {
  await enable(page);
  await page.addInitScript(() => {
    Object.defineProperty(PerformanceObserver, "supportedEntryTypes", { get() { throw Error("CANARY-observer"); } });
  });
  await page.goto("/next");
  await page.getByLabel("How far in Groups").selectOption("1");
  await page.getByRole("button", { name: "Begin", exact: true }).click();
  await expect(page.getByText(/^Question 1, of/)).toBeVisible();
  await page.addInitScript(() => Object.defineProperty(window, "sessionStorage", { get() { throw Error("CANARY-storage"); } }));
  await page.reload();
  await expect(page.getByText(/^Question 1, of/)).toBeVisible();
  expect(await snapshot(page)).toBeUndefined();
});

test("a failed placement request has no usable controls until a successful retry", async ({ page }) => {
  await enable(page);
  await page.route("**/next/data", (route) => route.fulfill({ status: 503, body: "CANARY-payload" }), { times: 1 });
  await page.goto("/next");
  await expect(page.getByRole("button", { name: "Try again" })).toBeVisible();
  await waitFor(page, "placement", "failed");
  expect(seen(await snapshot(page), "controls", "ok")).toBe(0);
  await page.getByRole("button", { name: "Try again" }).click();
  await waitFor(page, "controls", "ok");
  await waitFor(page, "placement", "ok");
  await page.evaluate(() => {
    const set = Storage.prototype.setItem;
    Storage.prototype.setItem = function (key, value) {
      if (key === "arche-next") throw new DOMException("CANARY-private", "QuotaExceededError");
      return set.call(this, key, value);
    };
  });
  await page.getByRole("button", { name: "Begin", exact: true }).click();
  await waitFor(page, "progress", "failed");
  expect(JSON.stringify(await snapshot(page))).not.toContain("CANARY");
});

test("a failed IndexedDB write is not reported as saved and the next edit survives reload", async ({ page }) => {
  await enable(page);
  await page.goto(reading);
  await waitFor(page, "controls", "ok");
  await page.evaluate(() => {
    const put = IDBObjectStore.prototype.put;
    IDBObjectStore.prototype.put = function (value, key) {
      if (this.name === "papers" && value.strokes?.length) {
        IDBObjectStore.prototype.put = put;
        throw new DOMException("CANARY-ink", "QuotaExceededError");
      }
      return put.call(this, value, key);
    };
  });
  await write(page, 400);
  await waitFor(page, "save", "failed");
  expect(seen(await snapshot(page), "save", "ok")).toBe(0);
  await write(page, 440);
  await waitFor(page, "save", "ok");
  const data = await snapshot(page);
  expect(seen(data, "ack", "ok")).toBe(0);
  expect(JSON.stringify(data)).not.toContain("CANARY");
  await page.reload();
  await expect(drawn(page)).toHaveCount(2);
});

test("offline, timeout, retry and acknowledgement are distinct from a local commit", async ({ page, context }) => {
  await enable(page);
  await signIn(page, "canary-sync");
  await page.goto(reading);
  await waitFor(page, "controls", "ok");
  await context.setOffline(true);
  await write(page, 400);
  await waitFor(page, "save", "ok");
  await waitFor(page, "sync", "offline");
  expect(seen(await snapshot(page), "ack", "ok")).toBe(0);
  await page.evaluate(() => {
    const original = window.fetch;
    window.fetch = (input, init) => {
      if (input === "/api/papers") {
        window.fetch = original;
        return Promise.reject(new DOMException("CANARY-credentials", "TimeoutError"));
      }
      return original(input, init);
    };
  });
  await context.setOffline(false);
  await waitFor(page, "sync", "timeout");
  expect(seen(await snapshot(page), "ack", "ok")).toBe(0);
  await look(page);
  await waitFor(page, "ack", "ok");
  await waitFor(page, "sync", "recovered");
  const data = await snapshot(page);
  expect(seen(data, "sync", "retry")).toBeGreaterThanOrEqual(2);
  expect(data?.cells.some((c) => c.operation === "pending" && c.size === "<=1")).toBe(true);
  expect(data?.cells.some((c) => c.operation === "age" && c.duration !== "unknown")).toBe(true);
  expect(data?.cells.some((c) => c.operation === "ack" && c.outcome === "ok" && c.duration !== "unknown")).toBe(true);
  expect(JSON.stringify(data)).not.toMatch(/canary|equal-cosets|example\.org|user-|credentials/i);
});

test.describe("a cached reading", () => {
  test.use({ serviceWorkers: "allow" });
  test("offline fallback is distinct from a network hint and reconnect", async ({ context, page }) => {
    await enable(page);
    await page.goto(reading);
    await waitFor(page, "controls", "ok");
    await page.evaluate(() => navigator.serviceWorker.ready);
    await expect.poll(() => page.evaluate(async () => !!(await caches.match(location.pathname))), { timeout: 15_000 }).toBe(true);
    await context.setOffline(true);
    const response = await page.reload();
    expect(response?.fromServiceWorker()).toBe(true);
    expect(response?.headers()["x-kept"]).toBeTruthy();
    await waitFor(page, "navigation", "fallback");
    await waitFor(page, "controls", "ok");
    await write(page, 400);
    await waitFor(page, "save", "ok");
    await context.setOffline(false);
    await waitFor(page, "connection", "recovered");
  });
});

test("divergent edits are observed at the merge, without changing either device's work", async ({ browser, page, context }) => {
  await enable(page);
  const second = await browser.newContext({ serviceWorkers: "block" });
  try {
    const other = await second.newPage();
    for (const p of [page, other]) {
      await signIn(p, "canary-conflict");
      await p.goto(reading);
      await expect(drawn(p)).toHaveCount(0);
    }
    await context.setOffline(true);
    await write(page, 400);
    await waitFor(page, "save", "ok");
    const taken = other.waitForResponse((response) => response.url().endsWith("/api/papers") && response.ok());
    await write(other, 470);
    await expect(drawn(other)).toHaveCount(1);
    await taken;
    await context.setOffline(false);
    await waitFor(page, "settle", "conflict");
    await expect(drawn(page)).toHaveCount(2);
    await waitFor(page, "ack", "ok");
    await look(other);
    await expect(drawn(other)).toHaveCount(2);
  } finally { await second.close(); }
});
