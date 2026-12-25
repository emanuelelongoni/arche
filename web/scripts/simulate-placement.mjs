// How well the placement does on invented learners. This compares ways of asking under stated
// assumptions; it says nothing about how people learn. Results: docs/proposals/next/README.md.
//
// Each learner is asked about one subject, with all it needs of others, the subjects in turn.
//
//   node scripts/simulate-placement.mjs [learners of each kind]
import { availableParallelism } from "node:os";
import path from "node:path";
import { Worker, isMainThread, parentPort, workerData } from "node:worker_threads";
import { ask, believe, depths, gains, proposals } from "../lib/study/known.ts";
import { placed } from "../lib/placed.ts";
import { readPlan } from "../lib/plan.ts";

const WAYS = ["edge", "even", "random", "fixed", "none"];
const KINDS = ["as the model thinks", "one step at a time, with holes"];
const FIXED = 12;

const dice = (a) => () => {
  a = (a + 0x6d2b79f5) | 0;
  let t = Math.imul(a ^ (a >>> 15), 1 | a);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};

/** What a learner really has, and how they answer. */
function learner(kind, nodes, random) {
  const has = nodes.map(() => false);
  if (kind === 0) {
    const d = depths(nodes);
    const t = random();
    nodes.forEach((n, i) => (has[i] = random() < (1 / (1 + Math.exp(-7 * (t * 1.3 - 0.15 - d[i])))) * (n.needs.every((j) => has[j]) ? 1 : 0.05)));
    return { has, slip: 0.12, guess: 0.2, unsure: 0.5 };
  }
  // Reads one reading after another, any that is open; then forgets one in ten. Careless, and guesses more.
  const goal = Math.floor(random() * nodes.length);
  for (let k = 0; k < goal; k++) {
    const open = nodes.flatMap((n, i) => (!has[i] && n.needs.every((j) => has[j]) ? [i] : []));
    if (open.length) has[open[Math.floor(random() * open.length)]] = true;
  }
  has.forEach((h, i) => h && random() < 0.1 && (has[i] = false));
  return { has, slip: 0.2, guess: 0.3, unsure: 0.3 };
}

function run(way, kind, seed, nodes, stop) {
  const random = dice(seed * 7919 + kind);
  const who = learner(kind, nodes, random);
  // What they say about themselves is about right: one of four steps, and one time in three the next one.
  let from = Math.round((who.has.filter(Boolean).length / nodes.length) * 3);
  if (random() < 0.33) from = Math.min(3, Math.max(0, from + (random() < 0.5 ? 1 : -1)));
  const guess = nodes.map(() => 0.2);
  const left = nodes.map(() => 2);
  const evidence = [];
  const far = [from / 3];
  let b = believe(nodes, far, evidence);
  for (;;) {
    const open = left.map((l) => l > 0);
    let i;
    if (stop) i = ask(b, open, guess, evidence.length, { fewest: 5, most: 12 });
    else if (way === "none" || evidence.length === FIXED) i = null;
    else if (way === "edge") { const g = gains(b, guess); i = open.reduce((m, o, j) => (o && (m < 0 || g[j] > g[m]) ? j : m), -1); }
    else if (way === "even") i = open.reduce((m, o, j) => (o && (m < 0 || Math.abs(b.held[j] - 0.5) < Math.abs(b.held[m] - 0.5)) ? j : m), -1);
    else if (way === "random") do i = Math.floor(random() * nodes.length); while (!open[i]);
    else i = Math.floor(((evidence.length + 0.5) * nodes.length) / FIXED);
    if (i === null) break;
    left[i]--;
    const x = random();
    const answer = who.has[i] ? (x < 1 - who.slip ? "right" : "wrong") : x < who.guess ? "right" : x < who.guess + who.unsure ? "unsure" : "wrong";
    evidence.push({ of: i, answer, guess: 0.2 });
    b = believe(nodes, far, evidence);
  }
  const best = proposals(b, { worth: nodes.map(() => 1) }).slice(0, 3);
  const fits = (i) => !who.has[i] && nodes[i].needs.every((j) => who.has[j]);
  const all = nodes.every((_, i) => who.has[i]);
  return {
    asked: evidence.length,
    right: who.has.filter((h, i) => h === b.held[i] > 0.5).length / nodes.length,
    first: all || !best.length ? null : fits(best[0]) ? 1 : 0,
    // Ready: everything needed is there, whether or not the reading itself is new.
    ready: all || !best.length ? null : nodes[best[0]].needs.every((j) => who.has[j]) ? 1 : 0,
    three: all || !best.length ? null : best.filter(fits).length / best.length,
    // How near the stated chances come to the truth.
    brier: b.held.reduce((a, p, i) => a + (p - who.has[i]) ** 2, 0) / nodes.length,
  };
}

const mean = (l) => l.reduce((a, b) => a + b, 0) / l.length;
if (isMainThread) {
  const each = Number(process.argv[2] ?? 200);
  const root = path.join(import.meta.dirname, "..", "..");
  const all = placed(root, readPlan(root));
  const subjects = [...new Set(all.map((p) => p.tree))].map((tree) => {
    const way = new Set();
    const add = (i) => way.has(i) || (way.add(i), all[i].needs.forEach(add));
    all.forEach((p, i) => p.tree === tree && add(i));
    const own = [...way].sort((x, y) => x - y);
    return own.map((i) => ({ id: all[i].id, needs: all[i].needs.map((j) => own.indexOf(j)) }));
  });
  const jobs = KINDS.flatMap((_, kind) => [...WAYS.map((way) => ({ way, kind, stop: false })), { way: "edge", kind, stop: true }]);
  const seeds = Array.from({ length: each }, (_, i) => i + 1);
  const workers = Math.min(4, availableParallelism());
  const parts = await Promise.all(
    Array.from({ length: workers }, (_, w) => new Promise((ok, no) => new Worker(import.meta.filename, { workerData: { subjects, jobs, seeds: seeds.filter((s) => s % workers === w) } }).on("message", ok).on("error", no))),
  );
  console.log(`${all.length} readings in ${subjects.length} subjects, ${each} invented learners of each kind`);
  jobs.forEach((j, k) => {
    const rows = parts.flatMap((p) => p[k]);
    const m = (key) => mean(rows.map((r) => r[key]).filter((x) => x !== null)).toFixed(3);
    console.log([KINDS[j.kind].padEnd(32), (j.stop ? "edge, with stop" : j.way).padEnd(16), `asked ${m("asked")}`, `right ${m("right")}`, `brier ${m("brier")}`, `first fits ${m("first")}`, `first ready ${m("ready")}`, `of three ${m("three")}`].join("  "));
  });
} else {
  const { subjects, jobs, seeds } = workerData;
  parentPort.postMessage(jobs.map((j) => seeds.map((s) => run(j.way, j.kind, s, subjects[s % subjects.length], j.stop))));
}
