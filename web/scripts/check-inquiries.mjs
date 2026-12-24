// Compares data/garden.json and the written developments with the plan. Exits 1 on a mismatch. What the plan
// says of itself (its order, its form, whether its atoms exist) is checked by tools/levels.py.
//   node scripts/check-inquiries.mjs
import { existsSync, readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { readPlan } from "../lib/plan.ts";

const web = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
const root = process.env.ARCHE_ROOT ?? path.join(web, "..");
const garden = JSON.parse(readFileSync(path.join(web, "data/garden.json"), "utf8"));
const errors = [];

const plan = readPlan(root);
const inquiries = plan.trees.flatMap((t) => t.treatises.flatMap((s) => s.inquiries.map((q) => ({ ...q, tree: t.id }))));
const designed = inquiries.filter((q) => q.designed);
const devs = new Set(readdirSync(path.join(root, "library/developments")).filter((f) => /^dev\..*\.md$/.test(f)).map((f) => f.slice(0, -3)));

// Every written development stands in one designed inquiry, and what the plan calls written is.
const home = new Map();
for (const q of inquiries)
  for (const r of q.readings) {
    if (!r.exists) continue;
    if (!devs.has(r.exists)) errors.push(`${q.id}/${r.id}: ${r.exists} is not written`);
    if (home.has(r.exists)) errors.push(`${r.exists} stands in ${home.get(r.exists)} and in ${q.id}/${r.id}`);
    if (!q.designed) errors.push(`${q.id}: holds ${r.exists} and is not designed, so the garden does not show it`);
    home.set(r.exists, `${q.id}/${r.id}`);
  }
for (const d of devs) if (!home.has(d)) errors.push(`${d} is written and stands in no inquiry`);

for (const q of designed) if (!q.title) errors.push(`${q.id}: designed, and without a title`);
for (const name of Object.keys(garden.places)) if (!designed.some((q) => q.id === name)) errors.push(`places: there is no designed inquiry "${name}"`);
for (const s of garden.shelves) {
  if (!plan.trees.some((t) => t.id === s.tree)) errors.push(`shelves: there is no tree "${s.tree}"`);
  if (!existsSync(path.join(root, "library/index", s.index, "edition.json"))) errors.push(`shelves: there is no index "${s.index}"`);
}

// An old address leads to a page that exists, and is not itself one.
const pages = new Set([...inquiries.map((q) => `/inquiry/${q.id}`), ...[...devs].map((d) => `/read/${d}`), ...designed.flatMap((q) => q.readings.map((r) => `/read/${q.id}.${r.id}`))]);
for (const [from, to] of Object.entries(garden.moved)) {
  if (pages.has(from)) errors.push(`moved: ${from} is a page`);
  if (!pages.has(to)) errors.push(`moved: ${from} leads to ${to}, which is no page`);
}

for (const e of errors) console.error("error:", e);
console.log(`${plan.trees.length} trees, ${inquiries.length} inquiries, ${designed.length} designed with ${designed.reduce((n, q) => n + q.readings.length, 0)} readings, ${home.size} written; ${Object.keys(garden.moved).length} old addresses; ${errors.length} errors`);
process.exit(errors.length ? 1 : 0);
