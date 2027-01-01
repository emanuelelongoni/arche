// Joins two versions of a module, for git: `node imports.mjs <base> <ours> <theirs> <path>`; the result replaces <ours>.
//
// Where both change the same lines, one side counts: the newer pull request, as everywhere at the desk. But the code that
// the whole site shares is first fitted to the working branch (DESK_FIRST) if that has changed the file since the pull
// request left it (DESK_FORK), and there the working branch counts: many pull
// requests are older, and their old lines would break the site for all texts. A file where a pull request lost lines in
// this way is noted in DESK_LOST, and Review names it.
//
// Imports often stand together at the top, so one side may throw out an import that the rest of the file still needs. Such
// an import is put back. And where both added one function at different places, git keeps it twice; the desk keeps it once.
import { spawnSync } from "node:child_process";
import { appendFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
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

/** What a file makes at the left margin, by name. A type and a value may share a name, and a name may stand there twice for a good reason. */
const makes = (text) => Map.groupBy(text.matchAll(MADE), (m) => `${/^(?:\/\*\*[^]*?\*\/\n)?(?:export )?type /.test(m[0]) ? "type " : ""}${m[1] ?? m[2]}`);

/** The text without the copies of a function, constant or type that neither side has: those as in `newer` stay. */
export function once(text, newer, older = "") {
  const each = [newer, older].map(makes), drop = [];
  for (const [name, copies] of makes(text)) {
    const most = Math.max(1, ...each.map((side) => side.get(name)?.length ?? 0));
    if (copies.length <= most) continue;
    drop.push(...[...new Set([...copies.filter((m) => newer.includes(m[0].trim())), ...copies])].slice(most));
  }
  return drop.sort((a, b) => b.index - a.index).reduce((t, m) => t.slice(0, m.index) + t.slice(m.index + m[0].length), text);
}

const git = (...args) => spawnSync("git", args, { encoding: "utf8", maxBuffer: 1 << 28 });

if (import.meta.url === pathToFileURL(process.argv[1] ?? "").href) {
  const [base, ours, theirs, path = ""] = process.argv.slice(2), first = process.env.DESK_FIRST;
  const read = (file) => readFileSync(file, "utf8"), folder = mkdtempSync(join(tmpdir(), "desk-join-"));
  /** Not a text, or git cannot join it: git takes the failure for a conflict, and the desk then takes the newer side. */
  const merge = (side, ...files) => { if (git("merge-file", side, ...files).status !== 0) throw new Error("not joined"); };
  try {
    const mine = read(ours), other = read(theirs), merged = first && shared(path) ? git("show", `${first}:${path}`) : { status: 1 };
    let from = base, newer = theirs;
    if (merged.status === 0 && git("show", `${process.env.DESK_FORK}:${path}`).stdout !== merged.stdout) {
      [from, newer] = ["first", "newer"].map((name) => join(folder, name));
      writeFileSync(from, merged.stdout);
      writeFileSync(newer, merged.stdout);
      const conflicts = git("merge-file", "-p", newer, base, theirs).status;
      if (conflicts > 0 && conflicts < 128 && process.env.DESK_LOST) appendFileSync(process.env.DESK_LOST, `${path}\n`);
      merge("--ours", newer, base, theirs);
      writeFileSync(newer, whole(once(read(newer), merged.stdout, other), [merged.stdout, other]));
    }
    const late = read(newer);
    merge("--theirs", ours, from, newer);
    writeFileSync(ours, whole(once(read(ours), late, mine), [late, mine]));
  } catch {
    process.exitCode = 1;
  } finally {
    rmSync(folder, { recursive: true, force: true });
  }
}
