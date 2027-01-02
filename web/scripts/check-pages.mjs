// Asks a running server for every development, written or gathered, every inquiry and chapter and a
// spread of atoms, and looks for what must not be there, and for what must. Exits 1 on a fault.
//   npm run build && npm start &  then  node scripts/check-pages.mjs [origin] [how many atoms]
import { readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { parse } from "yaml";
import { onSite } from "../lib/subjectKeys.ts";
import { readPlan } from "../lib/plan.ts";

const web = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
const root = process.env.ARCHE_ROOT ?? path.join(web, "..");
const origin = process.argv[2] ?? "http://localhost:3000";
const want = Number(process.argv[3] ?? 600);

const devs = readdirSync(path.join(root, "library/developments")).filter((f) => /^dev\..*\.md$/.test(f) && onSite(f)).map((f) => `/read/${f.slice(0, -3)}`);
const clusters = readdirSync(path.join(root, "library/atoms"), { withFileTypes: true }).filter((d) => d.isDirectory() && onSite(d.name)).map((d) =>
  readdirSync(path.join(root, "library/atoms", d.name)).filter((f) => f.endsWith(".yaml")).sort().map((f) => `/atom/${f.slice(0, -5)}`),
);
const each = Math.ceil(want / clusters.length);
const atoms = clusters.flatMap((c) => Array.from({ length: Math.min(each, c.length) }, (_, i) => c[Math.floor(((i + 0.5) * c.length) / Math.min(each, c.length))]));
// The atoms whose page teaches.
const taught = readdirSync(path.join(root, "library/pages")).filter((f) => /^(?!README).*\.md$/.test(f) && onSite(f)).map((f) => `/atom/${f.slice(0, -3)}`);
const garden = JSON.parse(readFileSync(path.join(web, "data/garden.json"), "utf8"));
const plan = readPlan(root);
const all = plan.trees.flatMap((t) => t.treatises.flatMap((s) => s.inquiries));
const inquiries = all.map((q) => `/inquiry/${q.id}`);
const parts = all.flatMap((q) => q.chapters.map((_, i) => `/inquiry/${q.id}/${i + 1}`));
const trees = plan.trees.map((t) => `/plan/${t.id}`);
const guides = readdirSync(path.join(root, "library/guides")).filter((f) => f.endsWith(".md") && f !== "README.md").map((f) => `/guide/${f.slice(0, -3)}`);
const treatises = readdirSync(path.join(root, "library/treatises")).filter((f) => /^[a-z]+\.md$/.test(f)).map((f) => `/treatise/${f.slice(0, -3)}`);
const subjects = readdirSync(path.join(root, "library/subjects")).filter((f) => /^[a-z]+\.md$/.test(f)).map((f) => `/subject/${f.slice(0, -3)}`);
const arcs = readdirSync(path.join(root, "library/arcs")).filter((f) => /^[a-z]+\.md$/.test(f)).map((f) => `/arc/${f.slice(0, -3)}`);
const turns = readdirSync(path.join(root, "library/atlas")).filter((f) => /^[a-z]+\.md$/.test(f)).map((f) => `/atlas/${f.slice(0, -3)}`);
const shelved = garden.shelves;
// Entry by entry, what each chapter must show.
const chapters = new Map(
  shelved.flatMap((t) => {
    const dir = path.join(root, "library/index", t.index);
    const files = readdirSync(dir).filter((f) => /^chapter-.*\.json$/.test(f));
    return files.map((f) => [`/library/${t.name}/${/^chapter-(.*)\.json$/.exec(f)[1]}`, JSON.parse(readFileSync(path.join(dir, f), "utf8")).entries]);
  }),
);
const gathered = all.filter((q) => q.designed).flatMap((q) => q.readings.filter((r) => !r.exists && r.atoms.length).map((r) => `/read/${q.id}.${r.id}`));

const file = new Map(clusters.flat().map((u) => u.slice(6)).map((id) => [id, null]));
for (const d of readdirSync(path.join(root, "library/atoms"), { withFileTypes: true }))
  if (d.isDirectory()) for (const f of readdirSync(path.join(root, "library/atoms", d.name))) if (f.endsWith(".yaml")) file.set(f.slice(0, -5), path.join(root, "library/atoms", d.name, f));
/** On a gathered page: atoms that stand before something they need. */
function early(html) {
  const ids = [...html.matchAll(/<(?:section|div|article)[^>]* id="([a-z0-9.-]+)"/g)].map((m) => m[1]).filter((id) => file.has(id));
  const at = new Map(ids.map((id, i) => [id, i]));
  const wrongly = ids.flatMap((id, i) => {
    const a = parse(readFileSync(file.get(id), "utf8"));
    const needs = [...(a.requires ?? []), a.proves, a.refutes].filter(Boolean).map((r) => (typeof r === "string" ? r : r.id));
    return needs.filter((n) => at.get(n) > i).map((n) => `${id} stands before ${n}`);
  });
  return { ids, wrongly };
}

const wrong = {
  "KaTeX error": /katex-error/,
  "directive not resolved": /(?:>|\n):::?[a-z]/,
  "something missing": /is not in the library at present|Missing (?:note|figure):|has a form the reader does not know/,
  "raw [[": /\[\[[a-z]+\.[a-z]/,
  "placeholder left": /@@[MN]\d+@@|\]\[\^|\{\{\d+\}\}/,
  undefined: />undefined<|\bNaN\b/,
};
const stored = readdirSync(path.join(root, "library/atoms"), { withFileTypes: true }).filter((d) => d.isDirectory()).map((d) => d.name);
const families = stored.filter(onSite).map((name) => `/family/${name}`);
// What the repository holds of other subjects has no page.
const none = [...stored.filter((name) => !onSite(name)).map((name) => `/family/${name}`), ...readdirSync(path.join(root, "library/developments")).filter((f) => /^dev\..*\.md$/.test(f) && !onSite(f)).map((f) => `/read/${f.slice(0, -3)}`), ...[...file.keys()].filter((id) => !onSite(id)).map((id) => `/atom/${id}`)];
const views = ["rests-on", "throws-light-on", "is-a-case-of", "is-made-of", "is-proved-by"].flatMap((v) => [`/views/${v}`, `/views/data/${v}`]);
const queue = ["/", "/library", "/plan", ...views, ...trees, ...treatises, ...guides, ...subjects, ...arcs, ...turns, ...Object.keys(garden.moved), ...families, ...inquiries, ...parts, ...devs, ...gathered, ...shelved.map((t) => `/library/${t.name}`), ...chapters.keys(), ...new Set([...taught, ...atoms])];
const total = queue.length;
const bad = [];
const t0 = Date.now();
let slowest = 0;
let shown = 0;
let entries = 0;
await Promise.all(
  Array.from({ length: 12 }, async () => {
    for (let url; (url = queue.shift()); ) {
      const t = Date.now();
      const r = await fetch(origin + url);
      const text = await r.text();
      slowest = Math.max(slowest, Date.now() - t);
      if (r.status !== 200) bad.push(`${url}: status ${r.status}`);
      // What is shown, without the scripts and without the TeX kept for screen readers.
      const seen = text.replace(/<script[\s\S]*?<\/script>/g, "").replace(/<annotation[\s\S]*?<\/annotation>/g, "");
      // Treatises, subjects, arcs and turns of the atlas carry no notice of their own (the owner, 27 December 2026).
      // The data of a view is no page.
      if (!/^\/(treatise|subject|arc|atlas|views\/data)\//.test(url) && !/\bdrafts?\b/i.test(seen)) bad.push(`${url}: does not say that it is a draft`);
      if (url === "/library") for (const f of families) {
        if (!seen.includes(`href="${f}"`)) bad.push(`${url}: ${f} is not there`);
      }
      if (taught.includes(url) && !(seen.includes('class="pile"') && seen.includes('class="kin"'))) bad.push(`${url}: does not show its drills and neighbours`);
      if (url.startsWith("/family/") && !seen.includes('href="/atom/')) bad.push(`${url}: links to no atom`);
      if (gathered.includes(url)) {
        const { ids, wrongly } = early(seen);
        shown += ids.length;
        if (!ids.length) bad.push(`${url}: shows no atom`);
        if (!/is still to be written/.test(seen)) bad.push(`${url}: does not say that it is not written`);
        for (const w of wrongly) bad.push(`${url}: ${w}`);
      }
      for (const e of chapters.get(url) ?? []) {
        entries++;
        if (!seen.includes(`id="${e.id}"`)) bad.push(`${url}: ${e.id} is not there`);
        if (!e.atoms.some((a) => seen.includes(`href="/atom/${a}"`))) bad.push(`${url}: ${e.id} links to no atom`);
      }
      for (const [what, re] of Object.entries(wrong)) {
        const m = re.exec(seen);
        if (m) bad.push(`${url}: ${what}: ${seen.slice(Math.max(0, m.index - 60), m.index + 120).replace(/\s+/g, " ")}`);
      }
    }
  }),
);
for (const url of none) {
  const r = await fetch(origin + url);
  if (r.status !== 404) bad.push(`${url}: status ${r.status}, and it should not be on the site`);
}
for (const b of bad) console.error(b);
console.log(`${total} pages (${devs.length} written developments, ${gathered.length} gathered with ${shown} atoms, ${chapters.size} chapters with ${entries} entries, ${inquiries.length} inquiries with ${parts.length} chapters, ${families.length} families, ${atoms.length} atoms from ${clusters.length} clusters) in ${((Date.now() - t0) / 1000).toFixed(1)} s, slowest ${slowest} ms, ${bad.length} faults`);
process.exit(bad.length ? 1 : 0);
