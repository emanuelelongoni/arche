// Joins two versions of a module, for git: `node imports.mjs <base> <ours> <theirs> <path>`; the result replaces <ours>.
//
// Where both change the same lines, one side counts. For what belongs to one text that is the newer pull request, as
// everywhere at the desk. For the code that the whole site shares it is what is merged already: many pull requests are
// older than that, and their old lines would break the site for all texts. A text that needs its own change of the shared
// code then fails to build, and only its pull request waits outside (`blamed` in prepare.mjs).
//
// Imports often stand together at the top, so one side may throw out an import that the rest of the file still needs. Such
// an import is put back. And where both added one function at different places, git keeps it twice; the desk keeps it once.
import { spawnSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const IMPORT = /^import\s+(type\s+)?([^;"']*?)\s*from\s*("[^"]+"|'[^']+');[^\n]*\n/gm;

/** What a module imports: each name in the file, with the line that brings in this name alone. */
function brought(text) {
  const found = new Map();
  for (const [, type = "", what, from] of text.matchAll(IMPORT)) {
    const inner = what.match(/\{([^]*)\}/)?.[1] ?? "", outer = what.replace(/\{[^]*\}/, "");
    for (const part of outer.split(",").map((p) => p.trim()).filter(Boolean)) found.set(part.split(/\s+as\s+/).at(-1), `import ${type}${part} from ${from};\n`);
    for (const part of inner.split(",").map((p) => p.trim().replace(/\s+/g, " ")).filter(Boolean)) found.set(part.replace(/^type /, "").split(" as ").at(-1), `import ${type}{ ${part} } from ${from};\n`);
  }
  return found;
}

const code = (text) => text.replace(IMPORT, "").replace(/\/\*[^]*?\*\/|\/\/.*$/gm, "");
const uses = (text, name) => new RegExp(`(?<![\\w$.])${name.replace(/\$/g, "\\$&")}(?![\\w$])`).test(text);

/** The joined text with those imports of its two sides that it lost and still needs. */
export function whole(text, sides) {
  const has = brought(text), rest = code(text), put = [];
  const each = sides.map((side) => ({ names: brought(side), rest: code(side) }));
  for (const [name, line] of new Map(each.flatMap((side) => [...side.names]))) {
    if (has.has(name) || !uses(rest, name)) continue;
    // A side that uses the name without this import gives it a meaning of its own.
    if (each.every((side) => side.names.has(name) || !uses(side.rest, name))) put.push(line);
  }
  const start = Math.max(0, text.search(/^import\s/m));
  return text.slice(0, start) + put.join("") + text.slice(start);
}

/** Whether a file belongs to the site as a whole, and not to one text or to a list that every text adds to. */
export const shared = (path) => /^web\/(app|lib|inquiry|scripts|components)\//.test(path) && !/^web\/components\/(days|study\/(hands\/|objects\.tsx$))|^web\/lib\/days\//.test(path);

const MADE = /^(?:\/\*\*(?:(?!\*\/)[^])*\*\/\n)?(?:export )?(?:async )?(?:function\*? (\w+)[^]*?^\}|(?:const|type) (\w+)\b[^\n]*;)\n+/gm;

/** The text with each function, constant and type of the module made once: as in `newer` if the two differ. */
export function once(text, newer) {
  const all = Map.groupBy(text.matchAll(MADE), (m) => m[1] ?? m[2]), drop = [];
  for (const [, copies] of all) {
    if (copies.length < 2) continue;
    const keep = copies.find((m) => newer.includes(m[0].trim())) ?? copies[0];
    drop.push(...copies.filter((m) => m !== keep));
  }
  return drop.sort((a, b) => b.index - a.index).reduce((t, m) => t.slice(0, m.index) + t.slice(m.index + m[0].length), text);
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? "").href) {
  const [base, ours, theirs, path = ""] = process.argv.slice(2), mine = shared(path), sides = (mine ? [ours, theirs] : [theirs, ours]).map((f) => readFileSync(f, "utf8"));
  // Not a text, or git cannot join it: git takes the failure for a conflict, and the desk then takes the newer side.
  if (spawnSync("git", ["merge-file", mine ? "--ours" : "--theirs", ours, base, theirs]).status !== 0) process.exit(1);
  writeFileSync(ours, whole(once(readFileSync(ours, "utf8"), sides[0]), sides));
}
