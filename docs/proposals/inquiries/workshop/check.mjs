// Tests the inquiries: node check.mjs [name ...]. The links, the parts and the words of each text, then the inquiry's own check.mjs.
import fs from "node:fs";
import path from "node:path";
import { createRequire } from "node:module";
import { execFileSync } from "node:child_process";
import { parse } from "../../../../web/inquiry/parse.js";
const here = import.meta.dirname, root = path.join(here, "../../../.."), full = path.join(root, "library/inquiries");
const { parse: parseYaml } = createRequire(path.join(root, "web/package.json"))("yaml");
const only = process.argv.slice(2);
const kinds = ["piece", "try", "answer", "law", "read", "ours", "found"];
// A page does not speak about itself.
const itself = /\b(this|the present) (inquiry|chapter|page|text)\b|\b(the (next|last|first|second|third|fourth|fifth|sixth|seventh)|each) chapter\b|\bchapter (one|two|three|four|five|six|seven|\d)\b|\byou will (be asked|need to know)\b|\bcertificate\b|\bLean (4|certificate|proof|checked)\b/gi;
// Readings that this branch does not have yet may be on the base branch.
const known = new Set(fs.readdirSync(path.join(root, "library/developments")));
try {
  for (const f of execFileSync("git", ["-C", root, "ls-tree", "--name-only", "origin/claude/inquiry-uniform-fibres", "library/developments/"], { encoding: "utf8" }).split("\n")) known.add(path.basename(f));
} catch {
  console.log("the base branch is not fetched: only the readings of this branch are known");
}
const atoms = new Set(fs.readdirSync(path.join(root, "library/atoms"), { recursive: true }).filter((f) => f.endsWith(".yaml")).map((f) => path.basename(f, ".yaml")));

let bad = 0;
for (const id of fs.readdirSync(full).filter((f) => fs.existsSync(path.join(full, f, "text.md")) && (!only.length || only.includes(f)))) {
  const at = (f) => path.join(full, id, f);
  const no = (ok, why) => ok || (bad++, console.log(`${id}: ${why}`));
  const t = fs.readFileSync(at("text.md"), "utf8"), pieces = fs.readFileSync(at("pieces.js"), "utf8");
  const p = parse(t);
  for (const k of ["title", "question", "design", "needs", "form"]) no(p[k], `the head has no ${k}`);
  no(p.design === id, `its folder is not named after its design, ${p.design}`);
  no(/^#[0-9a-f]{6}$/.test(p.colour), "the head has no colour");
  for (const c of p.chapters) no(c.ask, `no question under "${c.title}"`);
  for (const [, r] of t.matchAll(/R:([\w.-]+)/g)) no(known.has(`${r}.md`), `no reading ${r}`);
  for (const [, a] of t.matchAll(/\(A:([^)]*)\)/g)) no(atoms.has(a), `no entry ${a}`);
  for (const [, k] of t.matchAll(/^:::(\w+)/gm)) no(kinds.includes(k), `no block ${k}`);
  for (const [l] of t.matchAll(/^:::read (?!.*\| \S).*$/gm)) no(false, `a reading without its title: ${l}`);
  const used = [...t.matchAll(/^:::piece (\w+)/gm)].map((m) => m[1]), made = [...pieces.matchAll(/^  (\w+)\(box\)/gm)].map((m) => m[1]);
  no(used.length === made.length && used.every((x) => made.includes(x)), `pieces in the text: ${used}; made: ${made}`);
  const tasks = [...t.matchAll(/^:::try (\w+)/gm)].map((m) => m[1]);
  no(new Set(tasks).size === tasks.length, "two tasks with one name");
  for (const [b] of t.matchAll(/^:::try [\s\S]*?^:::$/gm)) no(b.match(/^\+\+\+ Ours$/gm)?.length === 1, `not exactly one answer: ${b.slice(0, 40)}`);
  no([...t.matchAll(/^:::answer (\d)/gm)].map((m) => m[1]).join("") === "0123", "the question is not asked at the stages 0, 1, 2, 3 in this order");
  no(t.match(/^:::\w/gm).length === t.match(/^:::$/gm).length, "a block is not closed");
  no(!/[—–]/.test(t), "a dash");
  no(!t.includes("`"), "a name between backticks");
  no((t.replace(/\$\$[\s\S]*?\$\$/g, "").match(/\$/g) ?? []).length % 2 === 0, "an open $");
  t.split("\n").forEach((l, i) => !/^\w+: /.test(l) && [...l.matchAll(itself)].forEach((m) => no(false, `line ${i + 1} speaks about the page: "${m[0]}"`)));
  if (no(fs.existsSync(at("mathematics.yaml")), "no mathematics.yaml") === true) {
    const claims = parseYaml(fs.readFileSync(at("mathematics.yaml"), "utf8")) ?? [], laws = [...t.matchAll(/^:::law (.+)$/gm)].map((m) => m[1]);
    no(new Set(claims.map((c) => c.id)).size === claims.length, "two claims with one id");
    for (const { id: name, place, claim, lean } of claims) {
      no(name && place && claim && ["open", "certified"].includes(lean?.status), `the claim ${name} needs id, place, claim and lean with a status`);
      no(lean?.status !== "certified" || (lean.path && lean.declaration && lean.scope), `the certificate of ${name} needs path, declaration and scope`);
      no((String(claim).match(/\$/g) ?? []).length % 2 === 0, `an open $ in the claim ${name}`);
      for (const [, k] of String(place).matchAll(/\btry (\w+)/gi)) no(tasks.includes(k), `the claim ${name} stands in no task ${k}`);
      for (const [, k] of String(place).matchAll(/\blaw "([^"]+)"/gi)) no(laws.includes(k), `the claim ${name} stands in no law "${k}"`);
    }
  }
  const words = t.replace(/^:::.*$/gm, " ").replace(/\$\$?[^$]*\$\$?/g, " x ").split(/\s+/).filter((w) => /\w/.test(w)).length;
  if (no(fs.existsSync(at("check.mjs")), "no check.mjs of its own") === true) await import(at("check.mjs")).catch((e) => no(false, e.message));
  console.log(`${id}: ${words} words, a formula counted as one, ${p.chapters.length} chapters, ${tasks.length} tasks, ${used.length} pieces, ${(t.match(/\*On trust/g) ?? []).length} on trust`);
}
console.log(bad ? `${bad} to mend` : "all right");
process.exit(bad ? 1 : 0);
