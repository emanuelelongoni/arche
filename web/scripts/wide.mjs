// The displayed formulas of some readings that are wider than their column on a desk, so that the reader does not see their end.
//   npx next dev -p 3190 &
//   node scripts/wide.mjs http://localhost:3190 dev.a.b.c.d dev.e.f.g.h      prints how many pixels are hidden, and the formula
import { chromium } from "@playwright/test";

const [site, ...ids] = process.argv.slice(2);
const browser = await chromium.launch();
const page = await browser.newPage({ viewport: { width: 1280, height: 1000 } });
let count = 0;
for (const id of ids) {
  const answer = await page.goto(`${site}/read/${id}`, { waitUntil: "networkidle" });
  if (!answer?.ok()) throw new Error(`${id}: ${answer?.status()}`);
  // What is closed has no width. So answer each question of yes or no, and then open every fold.
  await page.waitForFunction(() => !document.querySelector("[data-waits]"));
  for (const pause of await page.locator("[data-study]:has(> [aria-live])").all()) {
    const button = pause.locator("button").first();
    if (await button.count()) await button.dispatchEvent("click");
  }
  const wide = await page.evaluate(() => {
    for (const fold of document.querySelectorAll("details")) fold.open = true;
    return [...document.querySelectorAll(".katex-display")].flatMap((formula) => {
      for (let box = formula; box && box !== document.body; box = box.parentElement) {
        const hidden = box.scrollWidth - box.clientWidth;
        if (hidden > 2 && getComputedStyle(box).overflowX !== "visible")
          return [`${hidden} px  ${formula.querySelector("annotation")?.textContent ?? ""}`];
      }
      return [];
    });
  });
  if (wide.length) console.log(`${id}\n  ${wide.join("\n  ")}`);
  count += wide.length;
}
console.log(`${count} formulas do not fit`);
await browser.close();
