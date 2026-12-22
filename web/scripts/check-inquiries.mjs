// Compares data/inquiries.json with the maps and the developments. Exits 1 on a mismatch.
//   node scripts/check-inquiries.mjs
import { readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { parse } from "yaml";

const web = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
const root = process.env.ARCHE_ROOT ?? path.join(web, "..");
const data = JSON.parse(readFileSync(path.join(web, "data/inquiries.json"), "utf8"));
const errors = [];
const notes = [];
const plain = (s) => s.toLowerCase().replace(/[^a-z0-9]/g, "");

const devs = new Map();
for (const f of readdirSync(path.join(root, "library/developments"))) {
  if (!/^dev\..*\.md$/.test(f)) continue;
  const meta = parse(readFileSync(path.join(root, "library/developments", f), "utf8").split("---\n")[1]);
  devs.set(meta.id, meta);
}

const handles = new Map();
const placed = new Set();
for (const q of data.inquiries) {
  const text = readFileSync(path.join(root, q.map), "utf8");
  const found = new Map([...text.matchAll(/^\*\*([a-z0-9-]+)\. (.+?)\*\*/gm)].map((m) => [m[1], m[2]]));
  handles.set(q.name, found);
  for (const [h, id] of Object.entries(q.written)) {
    const d = devs.get(id);
    if (!found.has(h)) errors.push(`${q.name}: the map has no development "${h}"`);
    if (!d) {
      errors.push(`${q.name}: ${h} is given as ${id}, which does not exist`);
      continue;
    }
    placed.add(id);
    const entry = /the entry "([^"]+)" in (\S+)/.exec(d.commission ?? "");
    if (entry && (entry[1] !== h || entry[2] !== q.map)) errors.push(`${id}: commissioned as "${entry[1]}" in ${entry[2]}, placed as ${h} in ${q.name}`);
    if (!entry && plain(found.get(h) ?? "") !== plain(d.title)) notes.push(`${id}: its title is no longer the question of "${h}" in the map`);
  }
}
for (const id of devs.keys()) if (!placed.has(id)) errors.push(`${id} is written and stands in no inquiry`);
for (const b of data.between) {
  if (!handles.get(b.from)?.has(b.needs)) errors.push(`between: ${b.from} has no "${b.needs}"`);
  if (!handles.get(b.to)?.has(b.for)) errors.push(`between: ${b.to} has no "${b.for}"`);
}
for (const n of notes) console.log("note:", n);
for (const e of errors) console.error("error:", e);
const planned = [...handles.values()].reduce((n, h) => n + h.size, 0) - placed.size;
console.log(`${data.inquiries.length} inquiries, ${placed.size} written developments, ${planned} planned, ${data.between.length} links between inquiries`);
process.exit(errors.length ? 1 : 0);
