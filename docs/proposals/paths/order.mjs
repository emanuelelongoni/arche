// The order proposed in README.md, tried on the real plan. Nothing on the site uses it yet.
//   cd web
//   node ../docs/proposals/paths/order.mjs subject:groups   the whole path, page by page
//   node ../docs/proposals/paths/order.mjs --measure        against the order of today, for every goal (about a minute)
// Needs `npm ci` in web/, and must be started there.
import { existsSync, readFileSync, readdirSync } from "node:fs";
import "../../../web/scripts/hooks.mjs";
const { nextData } = await import("../../../web/lib/next.ts");
const { plan } = await import("../../../web/lib/inquiries.ts");
const { below, legs, stops } = await import("../../../web/lib/study/way.ts");

const d = nextData();
const R = d.readings;
/** Every unit of levels 2 to 4: its level, its name, what it asks and the unit it belongs to. */
const unit = new Map();
for (const s of plan().trees) {
  unit.set(`s:${s.id}`, { level: 4, name: s.title, asks: s.shape });
  for (const t of s.treatises) {
    unit.set(`t:${t.id}`, { level: 3, name: t.title, asks: t.about, in: `s:${s.id}` });
    for (const q of t.inquiries) unit.set(`i:${q.id}`, { level: 2, name: q.title ?? q.question, asks: q.question, in: `t:${t.id}` });
  }
}
const pages = (folder, key, kind) => {
  const at = new URL(`../../../library/${folder}/`, import.meta.url);
  return readdirSync(at).filter((f) => f.endsWith(".md") && f !== "README.md").map((f) => [`${kind}:${new RegExp(`^${key}: (\\S+)`, "m").exec(readFileSync(new URL(f, at), "utf8"))?.[1]}`, f.slice(0, -3)]);
};
const text = new Map([...pages("treatises", "treatise", "t"), ...pages("subjects", "tree", "s")]);
/** The units a reading stands in, from the subject down to the inquiry. */
const chain = (i) => {
  const out = [];
  for (let u = `i:${R[i].inquiry}`; u; u = unit.get(u).in) out.unshift(u);
  return out;
};
const chains = R.map((_, i) => chain(i));

// ── 1. Which readings ─────────────────────────────────────────────────────────────────────────
export const wanted = (goal) => [...below(d, stops(d, goal).flatMap((s) => s.read))].sort((a, b) => a - b);
export const today = (goal) => [...new Set(legs(d, goal, "straight").flatMap((l) => l.read))];

// ── 2. In which order ─────────────────────────────────────────────────────────────────────────
/** What it costs the reader to go on with this reading after that one: a new inquiry, treatise or subject. */
const turn = (from, to) => {
  const [a, b] = [chains[from], chains[to]];
  return a[0] !== b[0] ? 4 : a[1] !== b[1] ? 2 : a[2] !== b[2] ? 1 : 0;
};
export const cost = (walk) => walk.slice(1).reduce((n, i, k) => n + turn(walk[k], i), 0);
/** How many readings lie between something and its use, on average. */
export const wait = (walk) => {
  const at = new Map(walk.map((i, k) => [i, k]));
  const l = walk.flatMap((i) => R[i].needs.map((j) => at.get(i) - at.get(j)));
  return l.length ? l.reduce((a, b) => a + b, 0) / l.length : 0;
};
/** How often one comes back to a unit that one had left. */
export const returns = (walk, level) => walk.slice(1).filter((i, k) => chains[i][4 - level] !== chains[walk[k]][4 - level]).length + 1 - new Set(walk.map((i) => chains[i][4 - level])).size;

/**
 * The cheapest walk that a beam search finds. A step reads as much of one inquiry as can be read in a row. Of walks that
 * cost the same, the one in which things are used sooner wins.
 */
export function order(goal, width = 60) {
  const want = wanted(goal);
  const rows = Map.groupBy(want, (i) => R[i].inquiry);
  let beam = [{ done: new Set(), walk: [], cost: 0 }];
  let best = null;
  while (beam.length) {
    const next = new Map();
    for (const b of beam)
      for (const [q, own] of rows) {
        const last = b.walk.at(-1);
        if (last !== undefined && R[last].inquiry === q) continue;
        const done = new Set(b.done);
        const row = [];
        for (let more = true; more; ) {
          more = false;
          for (const i of own) if (!done.has(i) && R[i].needs.every((j) => done.has(j))) (done.add(i), row.push(i), (more = true));
        }
        if (!row.length) continue;
        const now = { done, walk: [...b.walk, ...row], cost: b.cost + (last === undefined ? 0 : turn(last, row[0])) };
        if (now.walk.length === want.length) {
          if (!best || now.cost < best.cost || (now.cost === best.cost && wait(now.walk) < wait(best.walk))) best = now;
          continue;
        }
        const key = `${[...done].sort((a, b) => a - b)}|${q}`;
        if (!next.has(key) || next.get(key).cost > now.cost) next.set(key, now);
      }
    const open = (b) => [...rows.values()].filter((own) => own.some((i) => !b.done.has(i))).length;
    beam = [...next.values()].map((b) => ({ ...b, guess: b.cost + 1.6 * open(b) })).sort((a, b) => a.guess - b.guess || wait(a.walk) - wait(b.walk)).slice(0, width);
  }
  return best.walk;
}

// ── 3. Which pages of the higher levels, and when ─────────────────────────────────────────────
/** A unit is opened with a screen of its own if so many of its readings lie ahead, and otherwise with one line. */
const ENOUGH = 3;
/** So many opening screens at most before one reads. */
const SCREENS = 3;
export function itinerary(goal, has = () => false) {
  const walk = order(goal).filter((i) => !has(i));
  const own = new Set(stops(d, goal).flatMap((s) => s.read));
  const aim = goal.startsWith("subject:") ? [`s:${goal.slice(8)}`] : chains[[...own].at(-1)];
  const of = (u) => walk.filter((i) => chains[i].includes(u)).length;
  const opened = new Set();
  const out = [];
  let screens = 0;
  const openUnit = (u, full) => {
    if (opened.has(u)) return;
    opened.add(u);
    const screen = full && screens < SCREENS;
    screens += screen;
    out.push({ do: screen ? "open" : "line", u });
  };
  // Whether the path takes every reading on the spine of a unit. Only then is there something to close.
  const spine = (u) => R.flatMap((r, i) => (chains[i].includes(u) && r.role === "spine" ? [i] : []));
  const all = new Set(wanted(goal));
  const last = new Map();
  walk.forEach((i, k) => chains[i].forEach((u) => last.set(u, k)));
  // First where one wants to go, from the subject down.
  if (walk.length) aim.forEach((u) => openUnit(u, u === aim[0] || u === aim.at(-1)));
  walk.forEach((i, k) => {
    chains[i].forEach((u) => openUnit(u, of(u) >= ENOUGH));
    screens = 0;
    out.push({ do: "read", i });
    for (const u of [...chains[i]].reverse()) if (last.get(u) === k && spine(u).every((j) => all.has(j))) out.push({ do: "close", u });
  });
  return out;
}

const LEVEL = { 2: "Inquiry", 3: "Treatise", 4: "Subject" };
/** Minutes of the paper that a treatise earns with so many readings on the path, or 0. */
const paper = (n) => (n >= 10 ? 90 : n >= 5 ? 30 : 0);
const closing = (u, goal) => {
  const { level } = unit.get(u);
  if (level === 2) return "its question again, now answered by the reader, and mixed review";
  const minutes = level === 4 ? 180 : paper(wanted(goal).filter((i) => chains[i].includes(u)).length);
  return `${text.has(u) ? `the whole page /${level === 3 ? "treatise" : "subject"}/${text.get(u)}` : "the whole page (not written yet)"}, then first moves and problems${minutes ? `; a week later a paper of ${minutes} minutes` : ""}`;
};
function print(goal) {
  let n = 0;
  for (const x of itinerary(goal)) {
    if (x.do === "read") console.log(`${String(++n).padStart(4)}. ${R[x.i].plain}`);
    else {
      const { level, name } = unit.get(x.u);
      console.log(x.do === "close" ? `      CLOSE ${LEVEL[level]} “${name}”: ${closing(x.u, goal)}` : `${x.do === "open" ? "OPEN " : "line "} ${LEVEL[level]} “${name}”`);
    }
  }
}
const mean = (l) => (l.reduce((a, b) => a + b, 0) / l.length).toFixed(2);
function measure() {
  const goals = [...d.inquiries.map((q) => q.id), ...d.subjects.map((s) => `subject:${s.id}`)];
  for (const [name, f] of [["today", today], ["proposed", order]]) {
    const walks = goals.map((g) => f(g));
    for (const w of walks) {
      const at = new Map(w.map((i, k) => [i, k]));
      if (new Set(w).size !== w.length || w.some((i) => R[i].needs.some((j) => !(at.get(j) < at.get(i))))) throw new Error(`${name}: a reading stands before what it needs`);
    }
    console.log(`${name}: for ${goals.length} goals on average, returns to a subject ${mean(walks.map((w) => returns(w, 4)))}, a treatise ${mean(walks.map((w) => returns(w, 3)))}, an inquiry ${mean(walks.map((w) => returns(w, 2)))}; readings between a thing and its use ${mean(walks.map(wait))}`);
  }
  for (const g of goals) {
    const pages = itinerary(g);
    const open = new Set();
    let screens = 0;
    for (const x of pages) {
      if (x.do === "read") {
        if (chains[x.i].some((u) => !open.has(u))) throw new Error(`${g}: a unit was not opened`);
        screens = 0;
      } else if (x.do !== "close") (open.add(x.u), (screens += x.do === "open"));
      if (screens > SCREENS) throw new Error(`${g}: too many screens before a reading`);
    }
  }
  const first = d.inquiries.map((q) => [q.id, order(q.id)[0]]);
  console.log(`${first.length} inquiries: the first reading on the way lies in the inquiry itself for ${first.filter(([q, i]) => R[i].inquiry === q).length}, in its treatise for ${first.filter(([q, i]) => chains[i][1] === unit.get(`i:${q}`).in).length}, in its subject for ${first.filter(([q, i]) => chains[i][0] === unit.get(unit.get(`i:${q}`).in).in).length}`);
  const met = new Set(d.subjects.flatMap((s) => wanted(`subject:${s.id}`)).flatMap((i) => chains[i].slice(0, 2)));
  for (const k of ["s", "t"]) console.log(`${k === "s" ? "subjects" : "treatises"} with readings: ${[...met].filter((u) => u.startsWith(k)).length}, with a page: ${[...met].filter((u) => u.startsWith(k) && text.has(u)).length}`);
}
const goal = process.argv[2];
if (goal === "--measure") measure();
else if (goal) print(goal);
