// Puts the trial together in one folder: node build.mjs <folder>. Needs web/node_modules.
import fs from "node:fs";
import path from "node:path";
const here = import.meta.dirname;
const out = process.argv[2];
const web = path.join(here, "../../../../web");
fs.mkdirSync(path.join(out, "katex/fonts"), { recursive: true });
fs.mkdirSync(path.join(out, "fonts"), { recursive: true });
for (const f of fs.readdirSync(here)) if (/\.(js|css|html)$/.test(f)) fs.copyFileSync(path.join(here, f), path.join(out, f));
const css = fs.readFileSync(path.join(here, "trial.css"), "utf8");
for (const [, f] of css.matchAll(/url\(fonts\/([\w-]+\.woff2)\)/g)) fs.copyFileSync(path.join(web, "public/treatise", f), path.join(out, "fonts", f));
const K = path.join(web, "node_modules/katex/dist");
fs.copyFileSync(path.join(K, "katex.mjs"), path.join(out, "katex/katex.mjs"));
fs.writeFileSync(path.join(out, "katex/katex.min.css"), fs.readFileSync(path.join(K, "katex.min.css"), "utf8").replace(/,url\([^)]*\.(woff|ttf)\) format\("[^"]*"\)/g, ""));
for (const f of fs.readdirSync(path.join(K, "fonts"))) if (f.endsWith(".woff2")) fs.copyFileSync(path.join(K, "fonts", f), path.join(out, "katex/fonts", f));
