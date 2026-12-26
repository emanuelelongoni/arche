// Invented readers walk to an aim with the paths of /next, and with other ways to choose what comes next: how many
// readings each needs, how many of them were known already or could not be followed yet, and how often the reader has
// to change the inquiry. It compares ways under stated assumptions and says nothing about how people learn.
// Results: docs/proposals/next/evidence.md.
//
//   node scripts/simulate-paths.mjs <file with /next/data> [readers]
//
// With 60 readers it takes about a quarter of an hour.
import { readFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { Worker, isMainThread, parentPort, workerData } from "node:worker_threads";
import { ask, DAY, proposals } from "../lib/study/known.ts";
import { beliefOf, choose, scopeOf } from "../lib/study/next.ts";
import { aims } from "../lib/study/path.ts";
import { legs, stops, wayTo } from "../lib/study/way.ts";

const SETS = 300;
const flat = (d, s, way = "straight") => [...new Set(legs(d, s.goal, way).flatMap((l) => l.read))];
const was = (log, i) => log.some((l) => l.of === i && l.by !== "next");
/** The first in the order of the way that seems to be lacking. One that was read counts from `read` on. */
const inOrder = (have, way, read) => (d, b, s, log) => flat(d, s, way).find((i) => b.held[i] < (was(log, i) ? read : have)) ?? null;
const WAYS = {
  "whole way, nothing passed over": (d, b, s, log) => flat(d, s).find((i) => !was(log, i)) ?? null,
  "path 0.6, read 0.4": inOrder(0.6, "straight", 0.4),
  "path 0.7, read 0.4": inOrder(0.7, "straight", 0.4),
  "path 0.8, read 0.4": inOrder(0.8, "straight", 0.4),
  "ground up 0.85, read 0.4": inOrder(0.85, "ground", 0.4),
  "best next step on the way": (d, b, s) => {
    const way = wayTo(d, s.goal);
    const among = d.readings.map((_, i) => i);
    const worth = d.readings.map((r) => 1 + 0.15 * Math.log2(1 + r.opens));
    return proposals(b, { worth, not: new Set(among.filter((i) => !way.has(i))) })[0] ?? [...way].find((i) => b.held[i] < 0.5) ?? null;
  },
  "best next step without an aim": (d, b, s, log, now) => choose(d, b, log, { ...s, goal: null, focus: [...new Set([...wayTo(d, s.goal)].map((i) => d.subjects[d.readings[i].tree].id))] }, now)[0] ?? null,
};

const dice = (a) => () => {
  a = (a + 0x6d2b79f5) | 0;
  let t = Math.imul(a ^ (a >>> 15), 1 | a);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};

function walk(d, name, seed, least) {
  const random = dice(seed * 7919);
  // How far they have come differs from subject to subject, and they say it roughly.
  const far = d.subjects.map(() => (random() < 0.5 ? 0 : random()));
  const mind = [];
  d.readings.forEach((r, i) => (mind[i] = r.needs.every((j) => mind[j]) ? random() < least + (0.95 - least) * far[r.tree] : random() < 0.05));
  const all = aims(d).filter((g) => wayTo(d, g).size >= 6);
  const goal = all[Math.floor(random() * all.length)];
  const s = { v: 1, from: null, far: Object.fromEntries(d.subjects.map((t, k) => [t.id, Math.round(far[k] * 3) / 3])), focus: [], scope: null, lacks: [], began: null, ended: null, says: {}, later: {}, goal, way: null, grounds: [], set: {} };
  const log = [];
  let now = 1.75e12;
  const answer = (i, by) => {
    const right = random() < (mind[i] ? 0.87 : 0.22);
    const q = d.readings[i].questions[log.filter((l) => l.of === i).length % d.readings[i].questions.length];
    log.push({ drill: q.id, of: i, at: (now += 60_000), result: right ? "right" : random() < 0.6 ? "helped" : "wrong", by });
  };
  {
    const scope = scopeOf(d, `goal:${goal}`, s, log);
    for (let n = 0; n < scope.most; n++) {
      const b = beliefOf(d, log, s, now, SETS);
      const free = d.readings.map((_, i) => scope.among[i] && !log.some((l) => l.of === i));
      const of = ask(b, free, d.readings.map((r) => r.questions[0]?.guess ?? 0.2), n, scope);
      if (of === null) break;
      answer(of, "next");
    }
  }
  const aim = stops(d, goal).flatMap((x) => x.read);
  const out = { read: 0, known: 0, early: 0, turns: 0, there: 0 };
  let last = null;
  for (let step = 0; step < 90 && !aim.every((i) => mind[i]); step++) {
    now += DAY / 2;
    const i = WAYS[name](d, beliefOf(d, log, s, now, SETS), s, log, now);
    if (i === null || i === undefined) break;
    out.read++;
    if (mind[i]) out.known++;
    const ready = d.readings[i].needs.every((j) => mind[j]);
    if (!ready) out.early++;
    if (last !== null && d.readings[i].inquiry !== last) out.turns++;
    last = d.readings[i].inquiry;
    // What can be followed is mostly understood, and the rest seldom.
    if (!mind[i]) mind[i] = random() < (ready ? 0.9 : 0.35);
    answer(i, "drill");
    answer(i, "drill");
  }
  out.there = aim.filter((i) => mind[i]).length / aim.length;
  return out;
}

if (isMainThread) {
  const file = process.argv[2];
  const readers = Number(process.argv[3] ?? 200);
  const jobs = Object.keys(WAYS).flatMap((name) => [0.15, 0.6].map((least) => ({ name, least })));
  const rows = new Map();
  await Promise.all(
    Array.from({ length: availableParallelism() }, async () => {
      while (jobs.length) {
        const job = jobs.shift();
        rows.set(`${job.least < 0.5 ? "knows little" : "knows more"} | ${job.name}`, await new Promise((done, fail) => new Worker(new URL(import.meta.url), { workerData: { ...job, file, readers } }).once("message", done).once("error", fail)));
      }
    }),
  );
  console.log("reader | way | readings | of them known | too early | changes of inquiry | of the aim had at the end");
  for (const [name, x] of [...rows].sort()) console.log(`${name} | ${x.read.toFixed(1)} | ${x.known.toFixed(1)} | ${x.early.toFixed(1)} | ${x.turns.toFixed(1)} | ${(100 * x.there).toFixed(0)}%`);
} else {
  const { name, least, file, readers } = workerData;
  const d = JSON.parse(readFileSync(file, "utf8"));
  const sum = {};
  for (let k = 0; k < readers; k++) for (const [key, v] of Object.entries(walk(d, name, k, least))) sum[key] = (sum[key] ?? 0) + v / readers;
  parentPort.postMessage(sum);
}
