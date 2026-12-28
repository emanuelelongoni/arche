// Opens every chapter of an inquiry in Chromium, wide and as on a phone, with all answers unfolded, and says what is wrong:
//   node look.mjs <built folder> <name> <folder for the pictures>
// It leaves a picture of each chapter and of each piece. Look at them. Use each piece yourself too: this script does not.
import fs from "node:fs";
import http from "node:http";
import path from "node:path";
import { createRequire } from "node:module";
const { chromium } = createRequire("/opt/node-tools/")("playwright");
const [dir, id, out] = process.argv.slice(2);
fs.mkdirSync(out, { recursive: true });
const type = { ".js": "text/javascript", ".css": "text/css", ".html": "text/html", ".woff2": "font/woff2", ".svg": "image/svg+xml", ".jpg": "image/jpeg", ".png": "image/png" };
const server = http
  .createServer((q, r) => {
    const f = path.join(dir, path.normalize(new URL(q.url, "http://x").pathname).replace(/\/$/, "/index.html"));
    fs.readFile(f, (e, d) => (e ? r.writeHead(404).end() : r.writeHead(200, { "content-type": type[path.extname(f)] ?? "application/octet-stream" }).end(d)));
  })
  .listen(0);
const base = `http://localhost:${server.address().port}/`;
const browser = await chromium.launch();
let bad = 0;
for (const w of [1280, 390]) {
  const page = await browser.newPage({ viewport: { width: w, height: 900 } });
  const say = (...a) => (bad++, console.log(w, ...a));
  page.on("pageerror", (e) => say("error:", e.message));
  page.on("response", (r) => r.status() >= 400 && !r.url().endsWith("favicon.ico") && say("missing:", r.url()));
  await page.goto(base);
  const n = await page.locator(`.pilot ol a[href^="#${id}/"]`).count();
  for (let k = 1; k <= n; k++) {
    await page.goto(`${base}#${id}/${k}`);
    await page.waitForFunction((k) => document.querySelector("#chapters summary")?.textContent.startsWith(`${k} of`) && document.querySelector(".chapter footer"), k);
    await page.evaluate(() => document.querySelectorAll(".task").forEach((t) => [...t.querySelectorAll(".buttons button")].at(-1)?.click()));
    await page.waitForTimeout(300);
    const seen = await page.evaluate(() => {
      const bare = [...document.querySelectorAll(".body p, .body li, .body h2, .body h3")].map((e) => {
        const c = e.cloneNode(true);
        c.querySelectorAll(".katex").forEach((x) => x.remove());
        return c.textContent;
      });
      return {
        over: document.documentElement.scrollWidth - innerWidth,
        tex: [...document.querySelectorAll(".katex-error")].map((e) => e.textContent),
        raw: bare.filter((t) => /\$|\*\*|:::|\]\(/.test(t)),
        wide: [...document.querySelectorAll(".katex-display")].filter((e) => e.scrollWidth > e.clientWidth + 2).map((e) => e.querySelector("annotation")?.textContent),
      };
    });
    if (seen.over > 0) say(`chapter ${k} is ${seen.over} px too wide`);
    for (const t of seen.tex) say(`chapter ${k}: a formula with an error: ${t}`);
    for (const t of seen.raw) say(`chapter ${k}: signs left in the text: ${t.slice(0, 80)}`);
    for (const t of seen.wide) console.log(w, `chapter ${k}: a formula that scrolls: ${t}`);
    await page.screenshot({ path: path.join(out, `${k}-${w}.png`), fullPage: true });
    let i = 0;
    for (const f of await page.$$(".piece")) await f.screenshot({ path: path.join(out, `piece-${k}-${++i}-${w}.png`) });
  }
  if (!n) say(`no inquiry ${id}`);
  await page.close();
}
await browser.close();
server.close();
console.log(bad ? `${bad} to mend` : "nothing wrong found; now look at the pictures");
