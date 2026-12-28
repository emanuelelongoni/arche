// Puts the inquiries together in one folder: node build.mjs <folder> [name ...]. Without names, all of them. Needs web/node_modules.
import fs from "node:fs";
import path from "node:path";
import { parse } from "../../../../web/inquiry/parse.js";
const here = import.meta.dirname, web = path.join(here, "../../../../web"), full = path.join(web, "../library/inquiries"), shared = path.join(web, "inquiry"), K = path.join(web, "node_modules/katex/dist");
const [out, ...only] = process.argv.slice(2);
const write = (to, text) => (fs.mkdirSync(path.dirname(path.join(out, to)), { recursive: true }), fs.writeFileSync(path.join(out, to), text));
const put = (from, to) => write(to, fs.readFileSync(from));

const names = fs.readdirSync(full).filter((id) => fs.existsSync(path.join(full, id, "text.md")) && (!only.length || only.includes(id)));
const all = names.map((id) => {
  for (const f of fs.readdirSync(path.join(full, id))) if (/\.(js|css|jpg|png|svg)$/.test(f)) put(path.join(full, id, f), `${id}/${f}`);
  const text = fs.readFileSync(path.join(full, id, "text.md"), "utf8");
  // the texts travel as modules, so that no page has to fetch them
  write(`${id}/text.js`, `export default ${JSON.stringify(text)};\n`);
  const { title, question, colour, chapters } = parse(text);
  return { id, title, question, colour, chapters: chapters.map((c) => ({ title: c.title, ask: c.ask })) };
});
write("all.js", `export default ${JSON.stringify(all)};\n`);

for (const f of fs.readdirSync(here)) if (/\.(js|html)$/.test(f)) put(path.join(here, f), f);
for (const f of ["draw.js", "parse.js"]) put(path.join(shared, f), f);
write("kit.js", fs.readFileSync(path.join(shared, "kit.js"), "utf8").replace('"katex"', '"./katex/katex.js"'));
write("base.css", ["../../../../web/inquiry/piece.css", "base.css"].map((f) => fs.readFileSync(path.join(here, f), "utf8")).join("\n"));
for (const [, f] of fs.readFileSync(path.join(here, "base.css"), "utf8").matchAll(/url\(fonts\/([\w-]+\.woff2)\)/g)) put(path.join(web, "public/treatise", f), `fonts/${f}`);
put(path.join(K, "katex.mjs"), "katex/katex.js");
write("katex/katex.min.css", fs.readFileSync(path.join(K, "katex.min.css"), "utf8").replace(/,url\([^)]*\.(woff|ttf)\) format\("[^"]*"\)/g, ""));
for (const f of fs.readdirSync(path.join(K, "fonts"))) if (f.endsWith(".woff2")) put(path.join(K, "fonts", f), `katex/fonts/${f}`);
console.log(names.join(", "));
