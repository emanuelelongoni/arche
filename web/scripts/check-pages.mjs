// Asks a running server for every development and inquiry and for a spread of atoms, and looks for
// what must not be there. Exits 1 if anything is.
//   npm run build && npm start &  then  node scripts/check-pages.mjs [origin] [how many atoms]
import { readdirSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const web = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
const root = process.env.ARCHE_ROOT ?? path.join(web, "..");
const origin = process.argv[2] ?? "http://localhost:3000";
const want = Number(process.argv[3] ?? 600);

const devs = readdirSync(path.join(root, "library/developments")).filter((f) => /^dev\..*\.md$/.test(f)).map((f) => `/read/${f.slice(0, -3)}`);
const clusters = readdirSync(path.join(root, "library/atoms"), { withFileTypes: true }).filter((d) => d.isDirectory()).map((d) =>
  readdirSync(path.join(root, "library/atoms", d.name)).filter((f) => f.endsWith(".yaml")).sort().map((f) => `/atom/${f.slice(0, -5)}`),
);
const each = Math.ceil(want / clusters.length);
const atoms = clusters.flatMap((c) => Array.from({ length: Math.min(each, c.length) }, (_, i) => c[Math.floor(((i + 0.5) * c.length) / Math.min(each, c.length))]));
const inquiries = ["uniform-fibres", "orbit-sums", "quotients", "coset-actions", "complements"].map((q) => `/inquiry/${q}`);

const wrong = {
  "KaTeX error": /katex-error/,
  "directive not resolved": /(?:>|\n)::(?:atom|problem|check)\b/,
  "something missing": /is not in the library at present|has a form the reader does not know/,
  "raw [[": /\[\[[a-z]/,
  "placeholder left": /@@M\d+@@|\{\{\d+\}\}/,
  undefined: />undefined<|\bNaN\b/,
};
const queue = ["/", ...inquiries, ...devs, ...atoms];
const total = queue.length;
const bad = [];
const t0 = Date.now();
let slowest = 0;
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
      for (const [what, re] of Object.entries(wrong)) {
        const m = re.exec(seen);
        if (m) bad.push(`${url}: ${what}: ${seen.slice(Math.max(0, m.index - 60), m.index + 120).replace(/\s+/g, " ")}`);
      }
    }
  }),
);
for (const b of bad) console.error(b);
console.log(`${total} pages (${devs.length} developments, ${atoms.length} atoms from ${clusters.length} clusters) in ${((Date.now() - t0) / 1000).toFixed(1)} s, slowest ${slowest} ms, ${bad.length} faults`);
process.exit(bad.length ? 1 : 0);
