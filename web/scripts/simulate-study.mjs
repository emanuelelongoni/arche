// Months of study by invented learners with the engine of /next: when questions are worth their time, and what the
// reviews hold. It compares ways under stated assumptions and says nothing about how people learn. The learner
// forgets, and work on what stands on a reading keeps it alive as much as in the answers of Junyi Academy.
// Results: docs/proposals/next/evidence.md.
//
// The ways to compare may be named by a part of their names; all of them take hours, one with 12 learners and 84 days some minutes.
//
//   node scripts/simulate-study.mjs [learners] [days] [part of a name]
import { availableParallelism } from "node:os";
import path from "node:path";
import { Worker, isMainThread, parentPort, workerData } from "node:worker_threads";
import { placed, steps } from "../lib/placed.ts";
import { readPlan } from "../lib/plan.ts";
import { ask, DAY, opens } from "../lib/study/known.ts";
import { compose, MIX, over } from "../lib/study/stretch.ts";
import { beliefOf, choose, doubtful, due, mostDoubt, scopeOf } from "../lib/study/next.ts";

const WAYS = {
  "no reviews, no check-ups": { reviews: false, check: null },
  "reviews only": { reviews: true, check: null },
  "reviews only, two more a day": { reviews: true, check: null, daily: 6 },
  "check-up every two weeks": { reviews: true, check: (c) => c.day % 14 === 1 },
  "exam every month": { reviews: true, check: (c) => c.day % 28 === 1, most: 12 },
  "check-up after 3 readings": { reviews: true, check: (c) => c.read >= 3 },
  "check-up after 5 readings": { reviews: true, check: (c) => c.read >= 5 },
  "check-up after 8 readings": { reviews: true, check: (c) => c.read >= 8 },
  "check-up after 6 readings": { reviews: true, check: (c) => c.read >= 6 },
  "12 readings or four weeks": { reviews: true, check: (c) => doubtful(c.d, c.b, c.log, c.s, c.now) !== null },
};
// The way of the page once more, with learners who are not as the calculation expects.
const PAGE = WAYS["12 readings or four weeks"];
Object.assign(WAYS, {
  "learners: knew much before": { ...PAGE, knew: [0.4, 0.95] },
  "learners: knew here and there": { ...PAGE, scattered: true },
  "learners: learn elsewhere too": { ...PAGE, elsewhere: 2 },
  "learners: half does not stay": { ...PAGE, takes: 0.5 },
  "learners: had begun nothing": { ...PAGE, knew: [0, 0] },
});
for (const [name, way] of Object.entries(WAYS).filter(([n]) => n.startsWith("learners"))) WAYS[`${name}, no check-ups`] = { ...way, check: null };
// The larger goal of some weeks, for whoever studies everything, with different shares of going on and going wide.
const MIXES = { "one reading at a time": null, "only going on": { main: 8, deeper: 4, near: 0, far: 0 }, "with something near": { main: 5, deeper: 4, near: 3, far: 0 }, "the mix of the page": MIX, "wide": { main: 3, deeper: 2, near: 4, far: 3 }, "very wide": { main: 3, deeper: 0, near: 4, far: 5 } };
for (const [name, mix] of Object.entries(MIXES)) WAYS[`mix: ${name}`] = { ...PAGE, ...(mix && { mix }) };
const CHOSEN = Object.entries(WAYS).filter(([name]) => name.includes(isMainThread ? (process.argv[4] ?? "") : workerData.part));
const SETS = 300;
const REVIEWS = 4;

const dice = (a) => () => {
  a = (a + 0x6d2b79f5) | 0;
  let t = Math.imul(a ^ (a >>> 15), 1 | a);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};

function run(way, d, seed, days) {
  const random = dice(seed * 7919);
  const N = d.readings.length;
  const above = d.readings.map((_, i) => d.readings.flatMap((r, k) => (r.needs.includes(i) ? [k] : [])));
  // The truth: how long each thing lasts, and when it was last used. Some of it is there from the beginning.
  const mind = d.readings.map(() => null);
  const [least, most] = way.knew ?? [0, 0.5];
  const from = least + random() * (most - least);
  d.readings.forEach((r, i) => (way.scattered || r.needs.every((j) => mind[j])) && random() < from && (mind[i] = { lasts: 20 + 60 * random(), at: -10 * DAY }));
  const has = (i, now) => (mind[i] ? (1 + (0.2346 * (now - mind[i].at)) / DAY / mind[i].lasts) ** -0.5 : 0);
  const used = (i, now, part = 1) => {
    // Nothing is gained by using a thing again at once.
    const m = mind[i];
    m.lasts *= 1 + 1.5 * part * Math.min(1, (now - m.at) / DAY / m.lasts + 0.1);
    if (part === 1) m.at = now;
  };
  const log = [];
  const s = { v: 1, from: null, far: Object.fromEntries(d.subjects.map((t) => [t.id, from])), focus: [], scope: null, lacks: [], began: null, ended: null, says: {}, later: {}, goal: null, way: null, grounds: [], set: {} };
  let count = 0;
  const answer = (i, now, by) => {
    const there = random() < has(i, now);
    const right = random() < (there ? 0.87 : 0.22);
    const q = d.readings[i].questions[Math.floor(random() * 2)];
    log.push({ drill: q.id, result: right ? "right" : random() < 0.4 ? "helped" : "wrong", given: null, at: now, ...(by ? { by } : {}) });
    if (there) {
      used(i, now);
      for (const j of d.readings[i].needs) if (mind[j]) used(j, now, 0.28);
    } else if (mind[i] && random() < 0.6) mind[i] = { lasts: 4, at: now }; // The explanation brings it back.
    if (by) count++;
  };
  const place = (now, among, fewest, most) => {
    const seen = new Set();
    for (let n = 0; ; n++) {
      const b = beliefOf(d, log, s, now, SETS);
      const i = ask(b, among.map((a, k) => a && !seen.has(k)), d.readings.map(() => 0.2), n, { among, fewest, most });
      if (i === null) return;
      seen.add(i);
      answer(i, now, "next");
    }
  };
  place(0, d.readings.map(() => true), 6, 20);
  s.ended = 1;
  count = 0;
  let read = 0;
  let checks = 0;
  const fits = [];
  const ready = [];
  const brier = [];
  let readings = 0;
  for (let day = 1; day <= days; day++) {
    // What they learn at a weekend without the page, which hears nothing of it.
    for (let k = 0; day % 7 === 0 && k < (way.elsewhere ?? 0); k++) {
      const open = d.readings.flatMap((r, i) => (!mind[i] && r.needs.every((j) => mind[j]) ? [i] : []));
      if (open.length) mind[open[Math.floor(random() * open.length)]] = { lasts: 10 + 20 * random(), at: day * DAY };
    }
    if (day % 7 > 5 || day % 7 === 0) continue;
    const now = day * DAY;
    let b = beliefOf(d, log, s, now, SETS);
    if (way.mix && over(d, b, log, s, now)) s.stretch = compose(d, b, log, s, now, way.mix);
    let [next] = choose(d, b, log, s, now);
    if (way.reviews) for (const i of due(d, b, log, now, next).slice(0, way.daily ?? REVIEWS)) answer(i, now, "next");
    if (way.check?.({ day, read, d, b, log, s, now })) {
      const tree = mostDoubt(d, b, log) ?? 0;
      const { among } = scopeOf(d, `check:${d.subjects[tree].id}`, s, log);
      place(now, among, way.most ? 8 : 2, way.most ?? 6);
      s.ended = now + 1;
      read = 0;
      checks++;
    }
    b = beliefOf(d, log, s, now, SETS);
    brier.push(b.held.reduce((a, p, i) => a + (p - has(i, now)) ** 2, 0) / N);
    [next] = choose(d, b, log, s, now);
    if (next === undefined) break;
    const base = d.readings[next].needs.map((j) => has(j, now));
    ready.push(base.every((p) => p > 0.6) ? 1 : 0);
    fits.push(base.every((p) => p > 0.6) && has(next, now) < 0.5 ? 1 : 0);
    // Reading: it stays if what it needs is there.
    if (!mind[next] || has(next, now) < 0.5) {
      if (random() < (way.takes ?? 0.9) * base.reduce((a, p) => a * (0.35 + 0.65 * p), 1)) mind[next] = { lasts: 3 + 6 * random(), at: now };
    } else used(next, now);
    for (const j of d.readings[next].needs) if (mind[j]) used(j, now, 0.28);
    for (let k = 0; k < 3; k++) answer(next, now + 1000 * k);
    read++;
    readings++;
  }
  const end = (days + 30) * DAY;
  const mean = (l) => l.reduce((a, x) => a + x, 0) / Math.max(1, l.length);
  // Where both ends of a link between two subjects are there, one can see the link.
  const there = d.readings.map((_, i) => has(i, end) > 0.5);
  const links = d.links.filter(([i, j]) => there[i] && there[j]).length;
  const whole = Object.values(Object.groupBy(d.readings.map((r, i) => ({ q: r.inquiry, is: there[i] })), (x) => x.q)).filter((l) => l.every((x) => x.is)).length;
  const subjects = new Set(d.readings.flatMap((r, i) => (there[i] ? [r.tree] : []))).size;
  return { links, whole, subjects, readings, asked: count, checks, fits: mean(fits), ready: mean(ready), brier: mean(brier), kept: d.readings.reduce((a, _, i) => a + has(i, end), 0) };
}

if (isMainThread) {
  const learners = Number(process.argv[2] ?? 48);
  const days = Number(process.argv[3] ?? 112);
  const root = path.join(import.meta.dirname, "..", "..");
  const plan = readPlan(root);
  const all = placed(root, plan);
  const TREES = [...new Set(all.map((p) => p.tree))];
  const nodes = all.map((p) => ({ id: p.id, needs: p.needs, tree: TREES.indexOf(p.tree) }));
  const open = opens(nodes);
  const readings = nodes.map((n, i) => ({ ...n, helps: all.flatMap((x, j) => (x.id in all[i].reading.helps ? [j] : [])), inquiry: all[i].inquiry.id, role: all[i].reading.role, opens: open[i], written: true, minutes: 20, questions: [0, 1].map((k) => ({ id: `${n.id}#${k}`, guess: 0.2, needs: [] })) }));
  const links = readings.flatMap((r, i) => [...r.needs, ...r.helps].flatMap((j) => (readings[j].tree !== r.tree ? [[i, j]] : [])));
  const title = new Map(plan.trees.map((t) => [t.title, t.id]));
  const further = steps(root, plan, all).map((x) => ({ kind: x.kind, id: x.to, from: x.from, needs: x.needs, in: title.get(x.in) ?? x.in }));
  const d = { subjects: TREES.map((id) => ({ id, title: id })), readings, links, further, inquiries: [], background: [], devs: {}, owner: Object.fromEntries(readings.flatMap((r, i) => r.questions.map((q) => [q.id, i]))) };
  const workers = Math.min(4, availableParallelism());
  const parts = await Promise.all(Array.from({ length: workers }, (_, w) => new Promise((ok, no) => new Worker(import.meta.filename, { workerData: { d, days, part: process.argv[4] ?? "", seeds: Array.from({ length: learners }, (_, i) => i + 1).filter((x) => x % workers === w) } }).on("message", ok).on("error", no))));
  console.log(`${nodes.length} readings in ${TREES.length} subjects, ${learners} invented learners, ${days} days, one reading on each of five days a week`);
  CHOSEN.forEach(([name], k) => {
    const rows = parts.flatMap((p) => p[k]);
    const m = (key) => {
      const l = rows.map((r) => r[key]);
      const mean = l.reduce((a, b) => a + b, 0) / l.length;
      const err = Math.sqrt(l.reduce((a, b) => a + (b - mean) ** 2, 0) / l.length / l.length);
      return `${mean.toFixed(key === "asked" || key === "checks" || key === "kept" ? 1 : 3)}±${err.toFixed(key === "asked" || key === "checks" || key === "kept" ? 1 : 3)}`;
    };
    console.log(`${name.padEnd(28)} asked ${m("asked")}  check-ups ${m("checks")}  proposal fits ${m("fits")}  ready ${m("ready")}  brier ${m("brier")}  still there a month later ${m("kept")}  links ${m("links")}  whole inquiries ${m("whole")}  subjects ${m("subjects")}`);
  });
} else {
  const { d, days, seeds } = workerData;
  parentPort.postMessage(CHOSEN.map(([, way]) => seeds.map((x) => run(way, d, x, days))));
}
