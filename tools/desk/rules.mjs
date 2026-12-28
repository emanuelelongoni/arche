// Joins two versions of a style sheet, and keeps the rules of both. git calls it for each sheet that two branches
// changed: `node rules.mjs <base> <ours> <theirs>`; the result replaces <ours>. git's own way of keeping both sides
// goes line by line. Where two new rules end alike it keeps their last lines once, a bracket stays open, and
// everything below it applies to nothing.
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

const JOIN = "\u0001"; // stands for a line break inside a rule while git compares

/** The brackets of a sheet, without those in comments and strings. */
const brackets = (css) => [...css.matchAll(/\/\*[\s\S]*?\*\/|"(?:\\[\s\S]|[^"\\\n])*"|'(?:\\[\s\S]|[^'\\\n])*'|[{}]/g)].filter((m) => m[0] === "{" || m[0] === "}");

/** Is every bracket closed, and none closed that was not open? */
export function closed(css) {
  let depth = 0;
  for (const [b] of brackets(css)) if ((depth += b === "{" ? 1 : -1) < 0) return false;
  return depth === 0;
}

/** Each rule on one line. `whole` takes a block such as `@media` with all that is in it; otherwise the rules inside stay apart. */
export function lines(css, whole) {
  const open = [], spans = [];
  for (const { 0: b, index } of brackets(css)) {
    if (b === "{") {
      if (open.length) open.at(-1).inner = true;
      open.push({ from: index });
    } else {
      const block = open.pop();
      if (block && (whole ? !open.length : !block.inner)) spans.push([block.from, index]);
    }
  }
  let out = "", at = 0;
  for (const [from, to] of spans) {
    // A selector may stand on several lines. It begins after the last bracket, semicolon, comment or empty line.
    const before = css.slice(at, from), head = Math.max(...["{", "}", ";", "*/", "\n\n"].map((s) => { const i = before.lastIndexOf(s); return i < 0 ? 0 : i + s.length; }));
    const start = head + before.slice(head).match(/^\s*/)[0].length;
    out += before.slice(0, start) + (before.slice(start) + css.slice(from, to + 1)).replaceAll("\n", JOIN);
    at = to + 1;
  }
  return out + css.slice(at);
}

/** Both versions in one sheet. */
export function both(base, ours, theirs) {
  const folder = mkdtempSync(join(tmpdir(), "rules-"));
  try {
    let css;
    for (const whole of [false, true]) {
      const files = [ours, base, theirs].map((text, i) => { const file = join(folder, String(i)); writeFileSync(file, lines(text, whole)); return file; });
      css = execFileSync("git", ["merge-file", "-p", "--union", ...files], { encoding: "utf8", maxBuffer: 1 << 28 }).replaceAll(JOIN, "\n");
      if (closed(css)) return css;
    }
    throw new Error("The two style sheets cannot be joined: a bracket stays open.");
  } finally {
    rmSync(folder, { recursive: true });
  }
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? "").href) {
  const [base, ours, theirs] = process.argv.slice(2);
  writeFileSync(ours, both(...[base, ours, theirs].map((f) => readFileSync(f, "utf8"))));
}
