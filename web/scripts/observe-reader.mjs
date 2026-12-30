// A fresh synthetic browser for each visit. Serve a local build on localhost, with no account settings.
import { chromium } from "@playwright/test";
import { parseArgs } from "node:util";

const { values: { port, runs, off, way, baseline, actions } } = parseArgs({ options: {
  port: { type: "string", default: "3189" }, runs: { type: "string", default: "3" }, actions: { type: "boolean" },
  off: { type: "boolean", default: false }, way: { type: "boolean", default: false }, baseline: { type: "boolean", default: false },
} });
if (!/^\d{1,5}$/.test(port) || !/^[1-9]\d?$/.test(runs)) throw Error("Use a local port and 1–99 visits");
if (baseline && !off) throw Error("Compare a pre-change build with --off --baseline");
if (actions && off) throw Error("The action check needs the local observer");
const base = "http://localhost:" + port;
const routes = way ? { way: "/way" } : { home: "/", next: "/next", reading: "/read/dev.grp.cosets.lagrange.equal-cosets" };
// Check the same fresh, anonymous surfaces even when there is no observer. A shell alone
// (for instance a planner build missing its generated catalogue) invalidates the comparison.
const targets = {
  home: [".stage__say h1", ".stage__read"],
  next: [".desk.next p, .desk.next h2", ".desk.next :is(select,button):enabled"],
  reading: [".page--reading :is(.prose, .atom__body, .pause__ask)", ".case--shut button"],
  way: [".way-root #main .hero h1", ".way-root #main a.ask"],
};

// A separate synthetic run. Watch the page from document commit, before the application can
// observe server-rendered text. Exercise the reported control. Keep polling out of the CPU trial.
async function exercise(page, route) {
  const times = await page.evaluate(async ({ at, selector }) => {
    const seen = {};
    while (performance.now() < 65_000) {
      const now = Math.round(performance.now());
      const root = at === "way" ? Array.from(document.body?.children ?? []).find((el) => el.shadowRoot?.querySelector(".way-root"))?.shadowRoot : document;
      const text = root?.querySelector(selector);
      if (text?.getClientRects().length && text.checkVisibility({ visibilityProperty: true, opacityProperty: true })) seen.textMs ??= now;
      const cells = window.__archeDiagnostics?.snapshot().cells;
      if (cells) seen.observerMs ??= now;
      for (const op of ["readable", "controls"]) {
        if (cells?.some((c) => c.route === at && c.operation === op && c.outcome === "ok")) seen[op + "Ms"] ??= now;
      }
      if (seen.textMs && seen.readableMs && seen.controlsMs) return seen;
      await new Promise((resolve) => setTimeout(resolve, 50));
    }
    throw Error("Readiness timeout");
  }, { at: route, selector: targets[route][0] });
  if (route === "home") {
    await page.locator(".stage__read").first().click();
    await page.waitForFunction(() => location.pathname !== "/" || !!document.querySelector(".told"));
  } else if (route === "next") {
    await page.getByRole("button", { name: "Begin", exact: true }).click();
    await page.getByText(/^Question 1, of/).waitFor();
  } else if (route === "reading") {
    await page.locator(".case--shut button").click();
    await page.getByRole("toolbar", { name: "Writing" }).waitFor();
  } else {
    await page.getByRole("link", { name: "Find a journey" }).click();
    await page.locator("#q").fill("Sylow");
    await page.locator("#hits .hit").first().waitFor();
  }
  return times;
}

const browser = await chromium.launch();
try {
  for (const [route, path] of Object.entries(routes)) {
    for (let i = 0; i < Number(runs); i++) {
      const context = await browser.newContext({ viewport: { width: 360, height: 740 }, deviceScaleFactor: 2, isMobile: true, hasTouch: true, serviceWorkers: "block" });
      let external = 0, telemetry = 0;
      await context.routeWebSocket("**/*", (socket) => { external++; return socket.close(); });
      await context.route("**/*", (request) => {
        const url = new URL(request.request().url());
        if (url.origin !== base) external++;
        else if (url.pathname.startsWith("/_vercel/") || request.request().method() !== "GET") telemetry++;
        else return request.continue();
        return request.abort();
      });
      const page = await context.newPage();
      if (!off) await page.addInitScript(() => sessionStorage.setItem("arche:diagnostics", "local"));
      const tools = await context.newCDPSession(page);
      await tools.send("Network.enable");
      await tools.send("Network.emulateNetworkConditions", { offline: false, latency: 150, downloadThroughput: 200_000, uploadThroughput: 200_000 });
      await tools.send("Emulation.setCPUThrottlingRate", { rate: 4 });
      await tools.send("Performance.enable", { timeDomain: "threadTicks" });
      const cpu = async () => Object.fromEntries((await tools.send("Performance.getMetrics")).metrics.map((m) => [m.name, m.value]));
      const before = await cpu();
      const response = await page.goto(base + path, { waitUntil: actions ? "commit" : "load", timeout: 120_000 });
      if (!response.ok()) throw Error("Page unavailable: " + route);
      if (actions) {
        const times = await exercise(page, route);
        if (external || telemetry) throw Error("Unexpected request");
        console.log(JSON.stringify({ route, mode: "actions", external, telemetry, ...times, action: "ok" }));
        await context.close();
        continue;
      }
      await page.waitForTimeout(way ? 20_000 : 4000);
      const after = await cpu();
      const [text, control] = targets[route].map((selector) => page.locator(selector).first());
      if (!await text.isVisible() || !await control.isVisible() || !await control.isEnabled()) throw Error("Incomplete " + route + " surface");
      // One real keyboard interaction after the CPU interval. Fast interactions may have no INP sample.
      await page.keyboard.press("Tab");
      await page.waitForTimeout(800);
      const lab = await page.evaluate((planner) => {
        const resources = performance.getEntriesByType("resource");
        const js = resources.filter((r) => new URL(r.name).pathname.endsWith(".js"));
        return {
          ...(planner && { catalogueBytes: resources.find((r) => new URL(r.name).pathname === "/way-data.json")?.decodedBodySize }),
          jsBytes: js.reduce((n, r) => n + r.encodedBodySize, 0),
          decodedBytes: js.reduce((n, r) => n + r.decodedBodySize, 0),
          fcpMs: Math.round(performance.getEntriesByName("first-contentful-paint")[0]?.startTime ?? 0),
          diagnostics: window.__archeDiagnostics?.finish(),
        };
      }, way);
      if (way && !lab.catalogueBytes) throw Error("Missing planner catalogue");
      if (off === !!lab.diagnostics || external || (!baseline && telemetry)) throw Error("Unexpected diagnostic state or request");
      if (!off) for (const op of ["readable", "controls"]) {
        if (!lab.diagnostics.cells.some((c) => c.route === route && c.operation === op && c.outcome === "ok")) throw Error("Missing " + op + " for " + route);
      }
      console.log(JSON.stringify({ route, mode: off ? "off" : "local", external, telemetry,
        cpuMs: Math.round((after.TaskDuration - before.TaskDuration) * 1000),
        scriptMs: Math.round((after.ScriptDuration - before.ScriptDuration) * 1000), ...lab }));
      await context.close();
    }
  }
} finally {
  await browser.close();
}
