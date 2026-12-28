// How long a page takes on a phone: node scripts/speed.mjs <site> [phone|weak] [path…], for example against `next start`.
// "phone" is a middling phone on a slow 4G line, "weak" a cheap one on a poor line. Prints the median of three visits
// with empty stores: when the first text stood there, when everything had come, how long the page did not answer to the
// finger (what tasks take beyond 50 ms), how far things jumped, and the size. Let nothing else run beside it.
import { chromium } from "@playwright/test";

const [site, name = "phone", ...given] = process.argv.slice(2);
const { bits, latency, slower } = { phone: { bits: 1.6e6, latency: 150, slower: 4 }, weak: { bits: 4e5, latency: 400, slower: 6 } }[name];
const paths = given.length ? given : ["/", "/read/dev.ana.contract.banach.one-proof-many-spaces", "/atom/grp.sylow.conjugacy", "/inquiry/spectral", "/treatise/primes", "/map", "/find", "/next"];
const middle = (list) => Math.round(list.sort((a, b) => a - b)[list.length >> 1]);

const browser = await chromium.launch();
for (const path of paths) {
  const visits = [];
  for (let i = 0; i < 3; i++) {
    const context = await browser.newContext({ viewport: { width: 360, height: 740 }, deviceScaleFactor: 2, isMobile: true, hasTouch: true, serviceWorkers: "block" });
    const page = await context.newPage();
    await page.addInitScript(() => {
      window.seen = { busy: 0, jumps: 0 };
      new PerformanceObserver((l) => l.getEntries().forEach((e) => (window.seen.busy += e.duration - 50))).observe({ type: "longtask", buffered: true });
      new PerformanceObserver((l) => l.getEntries().forEach((e) => (window.seen.jumps += e.value))).observe({ type: "layout-shift", buffered: true });
    });
    const tools = await context.newCDPSession(page);
    let bytes = 0;
    tools.on("Network.loadingFinished", (e) => (bytes += e.encodedDataLength));
    await tools.send("Network.enable");
    await tools.send("Network.emulateNetworkConditions", { offline: false, latency, downloadThroughput: bits / 8, uploadThroughput: bits / 8 });
    await tools.send("Emulation.setCPUThrottlingRate", { rate: slower });
    await page.goto(new URL(path, site).href, { waitUntil: "load", timeout: 120_000 });
    await page.waitForTimeout(name === "weak" ? 6000 : 4000);
    const seen = await page.evaluate(() => ({ ...window.seen, text: performance.getEntriesByName("first-contentful-paint")[0]?.startTime ?? 0, load: performance.getEntriesByType("navigation")[0].loadEventEnd }));
    visits.push({ ...seen, bytes });
    await context.close();
  }
  const of = (key, times = 1) => middle(visits.map((v) => v[key] * times));
  console.log(`${path}\n  first text ${of("text")} ms, loaded ${of("load")} ms, not answering ${of("busy")} ms, jumps ${of("jumps", 1000) / 1000}, ${of("bytes", 1 / 1024)} KB`);
}
await browser.close();
