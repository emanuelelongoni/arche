// Still pictures of the site's pages, for the editor's desk: the real page as built, with its answers folded, and without
// the parts that need the site behind them (writing, checking, the map).
//
//   node tools/desk/snap.mjs <site> <texts.json> <folder> [shifted site]
//
// texts.json is written by tools/desk/collect.py. The shifted site is the same build started with its clock ahead, for the
// stories of days to come. Run it where `playwright` can be found.
import { createRequire } from "node:module";
import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { gzipSync } from "node:zlib";

const { chromium } = createRequire(join(process.cwd(), "x.js"))("playwright");
const katex = createRequire(new URL("../../web/package.json", import.meta.url))("katex");
const [site, list, folder, shifted = site] = process.argv.slice(2);
const file = JSON.parse(readFileSync(list, "utf8"));
const texts = file.texts.filter((t) => t.path);
mkdirSync(join(folder, "p"), { recursive: true });
// One pack of pages for each subject, each page compressed by itself: an artifact takes few files at a time.
const packs = {};
const pack = (t, page) => {
  const name = t.subject.toLowerCase().replace(/\W+/g, "-");
  t.pack = `p/${name}.json`;
  (packs[name] ??= []).push({ id: t.id, page: gzipSync(JSON.stringify(page)).toString("base64") });
};
const online = "https://www.arche.academy";

/** Opens what the reader would open by answering, one exercise after the other, and keeps each as it stands. */
async function unfold(page) {
  await page.evaluate(async () => {
    const wait = (ms = 30) => new Promise((r) => setTimeout(r, ms));
    const folded = (name, nodes) => {
      const d = document.createElement("details");
      d.append(Object.assign(document.createElement("summary"), { textContent: name }), ...nodes);
      return d;
    };
    for (const pile of document.querySelectorAll("main .pile")) {
      const kept = [];
      for (let i = 0; i < 12; i++) {
        const drill = pile.querySelector(".drill");
        const show = drill?.querySelector(".drill__link");
        if (!show) break;
        const asked = drill.cloneNode(true);
        asked.querySelectorAll(".drill__acts, [aria-live], .mathfield").forEach((e) => e.remove());
        asked.querySelectorAll("input, button, textarea, select").forEach((e) => (e.disabled = true));
        show.click();
        await wait();
        const told = drill.isConnected ? drill : pile.querySelector(".drill");
        const answer = told.cloneNode(true);
        answer.querySelector(".drill__ask")?.remove();
        answer.querySelectorAll("button:not([data-mark]), .drill__acts").forEach((e) => (e.closest(".drill__opts") ? 0 : e.remove()));
        kept.push([asked, folded("The answer", [answer])]);
        const next = [...pile.querySelectorAll(".pile__next button")].find((b) => b.textContent.trim() === "Next");
        if (!next) break;
        next.click();
        await wait();
      }
      if (kept.length) {
        const box = document.createElement("div");
        for (const pair of kept) box.append(...pair);
        pile.querySelector("header").after(box);
        for (let e = box.nextElementSibling; e; e = box.nextElementSibling) e.remove();
        pile.querySelector(".pile__dots")?.remove();
      }
    }
    for (const bubble of document.querySelectorAll("main .bubble")) {
      const last = [...bubble.querySelectorAll("button")].at(-1);
      last?.click();
      await wait();
      const live = bubble.parentElement?.querySelector("[aria-live]");
      if (live?.childNodes.length) {
        const right = bubble.querySelector('[data-mark="right"]')?.textContent;
        const said = Object.assign(document.createElement("p"), { textContent: right ? `${right}.` : "" });
        bubble.parentElement.replaceChild(folded("The answer", [said, ...live.cloneNode(true).childNodes]), live);
        bubble.remove();
      }
    }
  });
}

/** What is left when the scripts are gone. */
const strip = ({ online, known }) => {
  const main = document.querySelector("main");
  const crumbs = [...document.querySelectorAll("header a, header span")]
    .filter((e) => !e.closest("main") && /^\/(subject|plan|inquiry|library|family)/.test(e.getAttribute("href") ?? ""))
    .map((e) => e.textContent.trim()).filter(Boolean);
  const title = main.querySelector("h1")?.textContent.trim() ?? document.title;
  const words = main.innerText.split(/\s+/).length;
  main.querySelectorAll("script, details.answer, .mathfield, .answer__acts, .katex-mathml, textarea, iframe, dialog").forEach((e) => e.remove());
  // a button that does nothing here says so by not being there; what carries words stays
  main.querySelectorAll("button").forEach((b) => (b.closest(".drill, .proofs, figure") || b.textContent.trim().length > 24 ? (b.disabled = true) : b.remove()));
  main.querySelectorAll("a[href]").forEach((a) => {
    const to = a.getAttribute("href");
    if (to.startsWith("#")) return;
    const at = to.split("#")[0];
    if (known[at]) a.dataset.text = known[at];
    a.setAttribute("href", to.startsWith("/") ? online + to : to);
    a.setAttribute("target", "_blank");
    a.setAttribute("rel", "noopener");
  });
  main.querySelectorAll("img[src]").forEach((i) => i.setAttribute("src", i.src));
  return { title, crumbs, words, html: main.outerHTML, shell: document.documentElement.className, attrs: Object.fromEntries([...document.body.attributes].map((a) => [a.name, a.value])) };
};

const browser = await chromium.launch();
const known = Object.fromEntries(texts.map((t) => [t.path, t.id]));
const missing = [];
let styles = new Set(), shell = "";
const todo = [...texts];
async function worker() {
  const page = await browser.newPage({ viewport: { width: 1100, height: 900 }, reducedMotion: "reduce" });
  for (let t = todo.shift(); t; t = todo.shift()) {
    try {
      if (t.kind === "story") await page.clock.setSystemTime(Date.now() + 9 * 864e5); // the page asks the reader's clock too
      const answer = await page.goto((t.kind === "story" ? shifted : site) + t.path, { waitUntil: "load", timeout: 60000 });
      if (answer.status() !== 200) throw new Error(`status ${answer.status()}`);
      await page.waitForTimeout(400); // until the page has taken over its buttons
      await unfold(page);
      for (const s of await page.evaluate(() => [...document.querySelectorAll("link[rel=stylesheet]")].map((l) => l.href))) styles.add(s);
      const got = await page.evaluate(strip, { online, known });
      shell = got.shell;
      const images = [...got.html.matchAll(/src="(http:\/\/[^"]+)"/g)].map((m) => m[1]);
      for (const src of new Set(images)) {
        const r = await fetch(src.replaceAll("&amp;", "&"));
        if (r.ok) got.html = got.html.replaceAll(src, `data:${r.headers.get("content-type")};base64,${Buffer.from(await r.arrayBuffer()).toString("base64")}`);
      }
      pack(t, { shell: got.shell, attrs: got.attrs, html: got.html });
      Object.assign(t, { title: got.title, crumbs: got.crumbs, minutes: Math.max(1, Math.round(got.words / 170)) });
    } catch (e) {
      missing.push(`${t.path}: ${e.message.split("\n")[0]}`);
    }
  }
  await page.close();
}
await Promise.all([worker(), worker(), worker(), worker()]);
await browser.close();

let css = "";
for (const s of styles) {
  let text = await (await fetch(s)).text();
  const fonts = new Map();
  for (const [, url] of text.matchAll(/url\(["']?([^"')]+\.woff2)["']?\)/g)) {
    const r = await fetch(new URL(url, s));
    if (r.ok) fonts.set(url, `data:font/woff2;base64,${Buffer.from(await r.arrayBuffer()).toString("base64")}`);
  }
  text = text.replace(/,\s*url\([^)]*\.(woff|ttf)["']?\)\s*format\([^)]*\)/g, "");
  for (const [url, data] of fonts) text = text.replaceAll(url, data);
  css += `${text}\n`;
}
writeFileSync(join(folder, "site.css"), css);
const unescaped = (x) => x.replaceAll("&lt;", "<").replaceAll("&gt;", ">").replaceAll("&#x27;", "'").replaceAll("&quot;", '"').replaceAll("&amp;", "&");
for (const t of file.texts.filter((t) => t.kind === "corrections")) {
  const text = readFileSync(join(folder, "c", `${t.id.split(":")[1]}.html`), "utf8");
  pack(t, { shell, attrs: {}, html: text.replace(/\$([^$<]+)\$/g, (_, x) => katex.renderToString(unescaped(x), { throwOnError: false, output: "html" })) });
}
for (const [name, pages] of Object.entries(packs)) writeFileSync(join(folder, "p", `${name}.json`), `[\n${pages.sort((a, b) => a.id < b.id ? -1 : 1).map((p) => JSON.stringify(p)).join(",\n")}\n]\n`);
for (const f of ["index.html", "page.html", "frame.js"]) copyFileSync(join(import.meta.dirname, f), join(folder, f));
writeFileSync(list, JSON.stringify(file, null, 1));
console.log(`${texts.length - missing.length} pages, ${missing.length} missing`, missing.slice(0, 20).join("\n"));
