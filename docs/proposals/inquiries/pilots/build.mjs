// Puts the pilots together in one folder: node build.mjs <folder>. Needs web/node_modules.
import fs from "node:fs";
import path from "node:path";
const here = import.meta.dirname, out = process.argv[2], web = path.join(here, "../../../../web"), K = path.join(web, "node_modules/katex/dist");
fs.mkdirSync(path.join(out, "katex/fonts"), { recursive: true });
fs.mkdirSync(path.join(out, "fonts"), { recursive: true });
for (const f of fs.readdirSync(here)) {
  if (/\.(js|css|html)$/.test(f)) fs.copyFileSync(path.join(here, f), path.join(out, f));
  // the texts travel as modules, so that no page has to fetch them
  if (/\.md$/.test(f)) fs.writeFileSync(path.join(out, f.replace(".md", ".js")), `export default ${JSON.stringify(fs.readFileSync(path.join(here, f), "utf8"))};\n`);
}
fs.copyFileSync(path.join(here, "../trial/kit.js"), path.join(out, "kit.js"));
for (const [, f] of fs.readFileSync(path.join(here, "pilots.css"), "utf8").matchAll(/url\(fonts\/([\w-]+\.woff2)\)/g)) fs.copyFileSync(path.join(web, "public/treatise", f), path.join(out, "fonts", f));
fs.copyFileSync(path.join(K, "katex.mjs"), path.join(out, "katex/katex.js"));
fs.writeFileSync(path.join(out, "katex/katex.min.css"), fs.readFileSync(path.join(K, "katex.min.css"), "utf8").replace(/,url\([^)]*\.(woff|ttf)\) format\("[^"]*"\)/g, ""));
for (const f of ["AMS-Regular", "Main-Regular", "Main-Bold", "Main-Italic", "Math-Italic", "Size1-Regular", "Size2-Regular", "Size3-Regular", "Size4-Regular"]) fs.copyFileSync(path.join(K, "fonts", `KaTeX_${f}.woff2`), path.join(out, "katex/fonts", `KaTeX_${f}.woff2`));
