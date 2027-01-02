// Uses every piece of an inquiry in Chromium, wide and as on a phone, and says what is wrong:
//   node use.mjs <built folder> <name>
// It presses what can be pressed, moves the sliders and grips, and reports errors, things that cannot be reached with the mouse,
// and pieces whose height changes, so that the text under them jumps. It does not know what a piece should say: look at that yourself.
import fs from "node:fs";
import http from "node:http";
import path from "node:path";
import { createRequire } from "node:module";
const { chromium } = createRequire("/opt/node-tools/")("playwright");
const [dir, id] = process.argv.slice(2);
const type = { ".js": "text/javascript", ".css": "text/css", ".html": "text/html", ".woff2": "font/woff2" };
const server = http
  .createServer((q, r) => {
    const f = path.join(dir, path.normalize(new URL(q.url, "http://x").pathname).replace(/\/$/, "/index.html"));
    fs.readFile(f, (e, d) => (e ? r.writeHead(404).end() : r.writeHead(200, { "content-type": type[path.extname(f)] ?? "application/octet-stream" }).end(d)));
  })
  .listen(0);
const base = `http://localhost:${server.address().port}/`;
const browser = await chromium.launch();
const USE = "button, [role=button], select, input, .grip";
const MOST = 40; // different things tried in one piece
let bad = 0;
// The same numbers each time, so that a fault can be found again.
let seed = 7;
const any = (n) => (seed = (seed * 48271) % 2147483647) % n;
for (const w of [1280, 390]) {
  const page = await browser.newPage({ viewport: { width: w, height: 900 } });
  let where = "";
  const said = new Set();
  const say = (t) => !said.has(where + t) && (said.add(where + t), bad++, console.log(`${w} ${where}: ${t}`));
  page.on("pageerror", (e) => say(`error: ${e.message}`));
  await page.goto(base);
  const n = await page.locator(`.pilot ol a[href^="#${id}/"]`).count();
  if (!n) say(`no inquiry ${id}`);
  for (let k = 1; k <= n; k++) {
    await page.goto(`${base}#${id}/${k}`);
    await page.waitForFunction((k) => document.querySelector("#chapters summary")?.textContent.startsWith(`${k} of`) && document.querySelector(".chapter footer"), k);
    const pieces = page.locator(".piece");
    for (let p = 0; p < (await pieces.count()); p++) {
      const piece = pieces.nth(p);
      where = `chapter ${k}, piece ${p + 1}`;
      const height = async () => Math.round((await piece.boundingBox()).height);
      const seen = [await height()];
      const total = await piece.locator(USE).count();
      if (!total) say("nothing in it can be used");
      for (let i = 0; i < Math.min(total * 2, MOST); i++) {
        const now = await piece.locator(USE).count();
        const it = piece.locator(USE).nth(now <= MOST / 2 ? i % now : any(now));
        const what = await it.evaluate((e) => ({ tag: e.tagName, kind: e.type, off: e.disabled || e.ariaDisabled === "true" || !e.getClientRects().length, grip: e.classList.contains("grip"), name: e.getAttribute("aria-label") || e.closest("label")?.textContent || e.textContent }));
        if (what.off) continue;
        try {
          if (what.kind === "range") await it.evaluate((e, t) => ((e.value = +e.min + t * (e.max - e.min)), e.dispatchEvent(new Event("input", { bubbles: true }))), any(100) / 99);
          else if (what.tag === "SELECT") await it.selectOption({ index: any(await it.locator("option").count()) });
          else if (what.kind === "number" || what.kind === "text") await it.fill(String(any(20)));
          else if (what.grip) {
            await it.focus();
            for (let j = 0; j < 3; j++) await page.keyboard.press(["ArrowLeft", "ArrowRight", "ArrowUp", "ArrowDown"][any(4)]);
          } else await it.click({ timeout: 1200 });
        } catch (e) {
          say(`cannot be used: ${what.name.trim().slice(0, 60)} (${e.message.match(/<[^>]*> (?:from .*)?intercepts/)?.[0] ?? e.message.split("\n")[0]})`);
        }
        await page.waitForTimeout(30);
        seen.push(await height());
      }
      if (/class="|<span|\$[^$]+\$/.test(await piece.innerText())) say("signs of HTML or of a formula stand in its words");
      const [low, high] = [Math.min(...seen), Math.max(...seen)];
      if (high - low > 4) say(`its height goes from ${low} to ${high} pixels`);
    }
  }
  await page.close();
}
await browser.close();
server.close();
console.log(bad ? `${bad} to look at` : "every piece was used, nothing wrong found");
