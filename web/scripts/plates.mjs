// Pictures of everything in some readings that is taken in hand, at the width of a desk and of a phone, on one sheet each.
//   npx next dev -p 3190 &
//   node scripts/plates.mjs http://localhost:3190 dev.a.b.c.d dev.e.f.g.h      writes ../build/plates/1440.png and 390.png
import { mkdirSync } from "node:fs";
import { chromium } from "@playwright/test";

const [site, ...ids] = process.argv.slice(2);
const out = new URL("../../build/plates/", import.meta.url).pathname;
mkdirSync(out, { recursive: true });
const browser = await chromium.launch();
for (const [width, columns] of [[1440, 2], [390, 4]]) {
  const page = await browser.newPage({ viewport: { width, height: 1000 } });
  page.on("pageerror", (e) => console.log(`${page.url()}: ${e}`));
  const all = [];
  for (const id of ids) {
    await page.goto(`${site}/read/${id}`);
    await page.reload({ waitUntil: "networkidle" }); // a fresh dev server can leave a style sheet out the first time
    await page.waitForFunction(() => !document.querySelector("[data-waits]"));
    for (const plate of await page.locator(".plate").all()) all.push([id, (await plate.screenshot()).toString("base64")]);
  }
  const sheet = await browser.newPage({ viewport: { width: columns * (width === 390 ? 410 : 850), height: 600 } });
  await sheet.setContent(`<!doctype html><body style="margin:0;columns:${columns};column-gap:10px;font:12px sans-serif">${all.map(([id, p]) => `<div style="break-inside:avoid;margin-bottom:10px">${id}<br><img style="width:100%" src="data:image/png;base64,${p}"></div>`).join("")}`);
  await sheet.screenshot({ path: `${out}${width}.png`, fullPage: true });
  console.log(`${out}${width}.png: ${all.length} plates`);
}
await browser.close();
