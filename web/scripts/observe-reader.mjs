// A fresh synthetic browser for each visit. Serve a local build on localhost, with no account settings.
import { chromium } from "@playwright/test";
import { parseArgs } from "node:util";

const { values: { port, runs, off, way, baseline } } = parseArgs({ options: {
  port: { type: "string", default: "3189" }, runs: { type: "string", default: "3" },
  off: { type: "boolean", default: false }, way: { type: "boolean", default: false }, baseline: { type: "boolean", default: false },
} });
if (!/^\d{1,5}$/.test(port) || !/^[1-9]\d?$/.test(runs)) throw Error("Use a local port and 1–99 visits");
if (baseline && !off) throw Error("Compare a pre-change build with --off --baseline");
const base = "http://localhost:" + port;
const routes = way ? { way: "/way" } : { home: "/", next: "/next", reading: "/read/dev.grp.cosets.lagrange.equal-cosets" };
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
      const response = await page.goto(base + path, { waitUntil: "load", timeout: 120_000 });
      if (!response.ok()) throw Error("Page unavailable: " + route);
      await page.waitForTimeout(way ? 20_000 : 4000);
      const after = await cpu();
      // One real keyboard interaction after the CPU interval. Fast interactions may have no INP sample.
      await page.keyboard.press("Tab");
      await page.waitForTimeout(800);
      const lab = await page.evaluate(() => {
        const js = performance.getEntriesByType("resource").filter((r) => new URL(r.name).pathname.endsWith(".js"));
        return {
          jsBytes: js.reduce((n, r) => n + r.encodedBodySize, 0),
          decodedBytes: js.reduce((n, r) => n + r.decodedBodySize, 0),
          fcpMs: Math.round(performance.getEntriesByName("first-contentful-paint")[0]?.startTime ?? 0),
          diagnostics: window.__archeDiagnostics?.finish(),
        };
      });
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
