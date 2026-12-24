// Compares data/inquiries.json with the maps, the developments, the atoms and the chapters. Exits 1 on a mismatch.
//   node scripts/check-inquiries.mjs
import { existsSync, readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { parse } from "yaml";
import { parseMap, parseMeetings } from "../lib/maps.ts";

const web = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
const root = process.env.ARCHE_ROOT ?? path.join(web, "..");
const read = (f) => readFileSync(path.join(root, f), "utf8");
const data = JSON.parse(readFileSync(path.join(web, "data/inquiries.json"), "utf8"));
const errors = [];
const notes = [];
const plain = (s) => s.toLowerCase().replace(/[^a-z0-9]/g, "");

const devs = new Map();
for (const f of readdirSync(path.join(root, "library/developments"))) {
  if (!/^dev\..*\.md$/.test(f)) continue;
  const meta = parse(read(`library/developments/${f}`).split("---\n")[1]);
  devs.set(meta.id, meta);
}
const atoms = new Set();
for (const d of readdirSync(path.join(root, "library/atoms"), { withFileTypes: true }))
  if (d.isDirectory()) for (const f of readdirSync(path.join(root, "library/atoms", d.name))) if (f.endsWith(".yaml")) atoms.add(f.slice(0, -5));

// The chapters: every entry has atoms, and every atom exists.
const units = new Map();
const trees = new Map();
for (const t of data.trees) {
  if (trees.has(t.name)) errors.push(`two trees are called ${t.name}`);
  trees.set(t.name, t);
  if (!t.chapters) continue;
  const dir = `library/index/${t.chapters.index}`;
  for (const f of readdirSync(path.join(root, dir)).filter((f) => /^chapter-.*\.json$/.test(f)))
    for (const e of JSON.parse(read(`${dir}/${f}`)).entries) {
      units.set(e.id, e.atoms ?? []);
      if (!e.atoms?.length) errors.push(`${e.id} in ${f} has no atom`);
      for (const a of e.atoms ?? []) if (!atoms.has(a)) errors.push(`${e.id} names ${a}, which does not exist`);
    }
}

const maps = new Map();
const placed = new Set();
let gathered = 0;
let missing = 0;
for (const q of data.inquiries) {
  if (!trees.has(q.tree)) errors.push(`${q.name}: there is no tree "${q.tree}"`);
  const map = parseMap(read(q.map));
  const members = new Map(map.members.map((m) => [m.handle, m]));
  maps.set(q.name, { ...map, members });
  if (!members.size) errors.push(`${q.name}: no development found in ${q.map}`);
  for (const e of map.edges) for (const h of [e.from, e.to]) if (!members.has(h)) errors.push(`${q.name}: an edge names "${h}", which is no development of the map`);
  for (const [h, id] of Object.entries(q.written)) {
    const d = devs.get(id);
    if (!members.has(h)) errors.push(`${q.name}: the map has no development "${h}"`);
    if (!d) {
      errors.push(`${q.name}: ${h} is given as ${id}, which does not exist`);
      continue;
    }
    placed.add(id);
    const entry = /the entry "([^"]+)" in (\S+)/.exec(d.commission ?? "");
    if (entry && (entry[1] !== h || entry[2] !== q.map)) errors.push(`${id}: commissioned as "${entry[1]}" in ${entry[2]}, placed as ${h} in ${q.name}`);
    if (!entry && plain(members.get(h)?.question ?? "") !== plain(d.title)) notes.push(`${id}: its title is no longer the question of "${h}" in the map`);
  }
  if (!trees.get(q.tree)?.chapters) continue;
  // A tree whose maps name entries of the chapters: what is not written is gathered.
  for (const m of members.values()) {
    if (m.proposed && devs.has(m.proposed)) placed.add(m.proposed);
    if (q.written[m.handle] || devs.has(m.proposed)) continue;
    if (!m.names.length) {
      if (m.role === "spine") errors.push(`${q.name}: ${m.handle} stands on the spine and names no atoms`);
      continue;
    }
    if (!m.proposed) errors.push(`${q.name}: ${m.handle} names atoms and has no proposed id`);
    const found = m.names.filter((n) => units.has(n) || atoms.has(n));
    for (const n of m.names) if (!found.includes(n)) errors.push(`${q.name}: ${m.handle} names ${n}, which is neither an atom nor an entry of a chapter`);
    if (found.length) gathered++;
    missing += map.asked.filter((a) => a.for.includes(m.handle) && !atoms.has(a.id)).length;
  }
}
for (const id of devs.keys()) if (!placed.has(id)) errors.push(`${id} is written and stands in no inquiry`);
for (const b of data.between) {
  if (!maps.get(b.from)?.members.has(b.needs)) errors.push(`between: ${b.from} has no "${b.needs}"`);
  if (!maps.get(b.to)?.members.has(b.for)) errors.push(`between: ${b.to} has no "${b.for}"`);
}
let outer = 0;
for (const [name, map] of maps)
  for (const o of map.outer) {
    outer++;
    if (!maps.get(o.inquiry)?.members.has(o.from)) errors.push(`${name}: its map takes "${o.from}" from "${o.inquiry}", which has none`);
    if (!map.members.has(o.to)) errors.push(`${name}: its map gives "${o.from}" to "${o.to}", which it does not have`);
  }

// The roots: each stands on a row of the overview of the tree it leads to.
const treeOf = (name) => data.inquiries.find((q) => q.name === name)?.tree;
for (const l of data.across) {
  const what = `across: ${l.from} to ${l.to}`;
  if (!maps.has(l.from) || !maps.has(l.to)) errors.push(`${what}: no such inquiry`);
  else if (treeOf(l.from) === treeOf(l.to)) errors.push(`${what}: both stand on one tree`);
  if (l.for && !maps.get(l.to)?.members.has(l.for)) errors.push(`${what}: there is no "${l.for}"`);
  if (!["need", "comparison"].includes(l.kind)) errors.push(`${what}: "${l.kind}" is not a kind of root`);
  const overview = trees.get(treeOf(l.to))?.overview;
  if (!overview || !existsSync(path.join(root, overview))) errors.push(`${what}: its tree has no overview`);
  else if (!parseMeetings(read(overview)).has(l.row)) errors.push(`${what}: ${overview} has no row "${l.row}"`);
}

for (const n of notes) console.log("note:", n);
for (const e of errors) console.error("error:", e);
const planned = [...maps.values()].reduce((n, m) => n + m.members.size, 0) - placed.size - gathered;
console.log(
  `${data.trees.length} trees, ${data.inquiries.length} inquiries, ${placed.size} written developments, ${gathered} gathered, ${planned} planned; ${data.between.length + outer} links between inquiries of a tree, ${data.across.length} recorded between trees; ${units.size} entries in chapters; ${missing} atoms asked for and not written; ${errors.length} errors`,
);
process.exit(errors.length ? 1 : 0);
