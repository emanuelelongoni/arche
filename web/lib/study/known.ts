// What a reader probably has, from few answers, and what is worth doing next. No page and no store:
// only the calculation, so that it can be tested and simulated (scripts/simulate-placement.mjs). Why it is made
// so: docs/proposals/next/README.md.

/** A reading, and the places of the readings it needs. Whatever is needed stands earlier in the list. */
export interface Node {
  id: string;
  needs: number[];
  /** The place of its subject. A reader may have come far in one and have none of another. */
  tree?: number;
}
export type Answer = "right" | "wrong" | "unsure";
export interface Evidence {
  /** The place of the reading. */
  of: number;
  answer: Answer;
  /** The chance to answer rightly without having it. */
  guess: number;
  /** One step, two or three, or more: what the writer of the question judged. */
  hard?: 1 | 2 | 3;
  /** Less than 1 where the answer says less, as on the page that has just explained it, or long ago. */
  weight?: number;
  /** Given after the reading was read here. It says what came of the reading, and nothing about what was there before. */
  after?: boolean;
}

/** How often somebody who has a reading answers rightly, by how hard the question is; first where nobody has judged. */
const RIGHT = [0.88, 0.93, 0.87, 0.78];
export const rightly = (held: number, guess: number, hard = 0) => held * RIGHT[hard] + (1 - held) * guess;
/** How often a reading is held although something it needs is not. The needs of the plan are advice, not logic. */
const LOOSE = 0.05;
/** How often a reading that was read here is held after it, if what it needs was there, and if not: guesses. */
const TAKES = [0.4, 0.8];
/** Particles, and the steps in which somebody comes far in a subject. */
const MANY = 1200;
const STEPS = 11;
/** How often all sets are shaken at the end. */
const SHAKES = 6;

const chance = (e: Evidence, held: boolean) => {
  const g = Math.min(0.6, Math.max(0.12, e.guess));
  const r = RIGHT[e.hard ?? 0];
  // Somebody who has it and does not answer rightly slips twice as often as they say that they are not sure.
  const p = held ? (e.answer === "right" ? r : ((1 - r) * (e.answer === "wrong" ? 2 : 1)) / 3) : e.answer === "right" ? g : (1 - g) / 2;
  return p ** (e.weight ?? 1);
};

/** The same numbers every time, so that a page that is opened again says the same (mulberry32). */
function dice(seed: number) {
  let a = seed;
  return () => {
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/** The length of the longest way to each reading within its subject, from 0 to 1. */
export function depths(nodes: Node[]): number[] {
  const d: number[] = [];
  const top: number[] = [];
  nodes.forEach((n, i) => {
    d[i] = Math.max(0, ...n.needs.filter((j) => nodes[j].tree === n.tree).map((j) => d[j] + 1));
    top[n.tree ?? 0] = Math.max(top[n.tree ?? 0] ?? 1, d[i]);
  });
  return d.map((x, i) => x / top[nodes[i].tree ?? 0]);
}

export interface Belief {
  nodes: Node[];
  /** Sets of readings that fit the answers, one after another: 1 where a reading is held. */
  sets: Uint8Array;
  many: number;
  /** For each reading, how probable it is that it is held. */
  held: number[];
  /** That it is not held, and everything it needs is. */
  edge: number[];
}

/** How likely it is that somebody has come to each step in a subject, by what they said (0 to 1), or null where they said nothing. */
const reached = (f: number | null) =>
  Float64Array.from({ length: STEPS }, (_, t) => {
    const x = t / (STEPS - 1);
    // Whoever has not begun is at the first step. Few who say so have come farther, and most of whom nothing was asked.
    if (!f) return t ? (f === null ? 0.3 * Math.exp(-2.5 * x) : 0.15 * Math.exp(-4 * x) + 0.01) : 1;
    return Math.exp(-(((x - f) / 0.35) ** 2) / 2) + 0.05;
  });

/**
 * Sets of readings that fit the answers. A set is likely when each reading in it stands on what it needs, and when
 * it reaches about as far in each subject as the reader said (`from`, 0 to 1, or null where they said nothing; one
 * number serves for all). The sets are built reading by reading, each choice weighed by the answers about that
 * reading. When few sets carry most of the weight they are drawn anew. At the end all are shaken, so that they do not
 * stay alike: reading by reading, and one subject after the other as a whole. Without the second a set that has come
 * far in a subject hardly ever finds back, and with some hundred readings the outcome hung on the luck of the draw.
 *
 * What was held before and what was learned here are kept apart. Somebody who reads one page after the other and
 * answers well has learned those pages; it does not show that they knew the pages around them already. So the sets are
 * first of what was there before, and what was read here is added at the end.
 */
export function believe(nodes: Node[], from: number | (number | null)[], evidence: Evidence[], many = MANY, seed = 20261224): Belief {
  const N = nodes.length;
  const random = dice(seed);
  const deep = depths(nodes);
  const tree = nodes.map((n) => n.tree ?? 0);
  const T = Math.max(0, ...tree) + 1;
  const members = Array.from({ length: T }, (_, k) => tree.flatMap((x, i) => (x === k ? [i] : [])));
  const above: number[][] = nodes.map(() => []);
  nodes.forEach((n, i) => n.needs.forEach((j) => above[j].push(i)));
  // For each subject, the readings of others that need one of its own.
  const abroad = members.map((own, k) => [...new Set(own.flatMap((i) => above[i].filter((u) => tree[u] !== k)))]);
  // chances[t * N + i]: reading i is held by somebody who has come as far as t and has what it needs. After it the
  // logarithms of the four cases: held or not, and what it needs there or not.
  const chances = new Float64Array(STEPS * N);
  const logs = new Float64Array(4 * STEPS * N);
  for (let t = 0; t < STEPS; t++)
    deep.forEach((d, i) => {
      // At the first step one has not begun, and what somebody has is there by chance.
      const c = t ? Math.min(0.96, Math.max(0.04, 1 / (1 + Math.exp(-7 * ((t / (STEPS - 1)) * 1.3 - 0.15 - d))))) : 0.04;
      chances[t * N + i] = c;
      [1 - c * LOOSE, 1 - c, c * LOOSE, c].forEach((p, k) => (logs[(i * 4 + k) * STEPS + t] = Math.log(p)));
    });
  const far = members.map((_, k) => reached(typeof from === "number" ? from : (from[k] ?? null)));
  const total = far.map((f) => f.reduce((a, b) => a + b, 0));
  const draw = (w: Float64Array, sum: number) => {
    let x = random() * sum;
    for (let i = 0; i < w.length; i++) if ((x -= w[i]) < 0) return i;
    return w.length - 1;
  };
  const byReading: Evidence[][] = nodes.map(() => []);
  const learned: Evidence[][] = nodes.map(() => []);
  for (const e of evidence) (e.after ? learned : byReading)[e.of].push(e);
  // What the answers say about each reading, as chances if it is held and if it is not.
  const yes = Float64Array.from(byReading, (es) => es.reduce((p, e) => p * chance(e, true), 1));
  const no = Float64Array.from(byReading, (es) => es.reduce((p, e) => p * chance(e, false), 1));

  let sets = new Uint8Array(many * N);
  let reach = new Uint8Array(many * T);
  // How many of its needs each reading lacks, in each set.
  let lacks = new Uint8Array(many * N);
  const flip = (at: number, i: number, to: number) => {
    if (sets[at + i] === to) return;
    sets[at + i] = to;
    const up = above[i];
    for (let u = 0; u < up.length; u++) lacks[at + up[u]] += to ? -1 : 1;
  };
  for (let s = 0; s < many; s++) {
    for (let k = 0; k < T; k++) reach[s * T + k] = draw(far[k], total[k]);
    for (let i = 0; i < N; i++) lacks[s * N + i] = nodes[i].needs.length;
  }
  const weight = new Float64Array(many).fill(1);
  /** Draws the sets anew, evenly spaced, by their weights. */
  const renew = () => {
    const all = weight.reduce((a, b) => a + b, 0);
    const [oldSets, oldReach, oldLacks] = [sets, reach, lacks];
    sets = new Uint8Array(many * N);
    reach = new Uint8Array(many * T);
    lacks = new Uint8Array(many * N);
    const start = random();
    let sum = 0;
    let s = -1;
    for (let k = 0; k < many; k++) {
      const goal = ((k + start) / many) * all;
      while (s < many - 1 && sum <= goal) sum += weight[++s];
      sets.set(oldSets.subarray(s * N, (s + 1) * N), k * N);
      reach.set(oldReach.subarray(s * T, (s + 1) * T), k * T);
      lacks.set(oldLacks.subarray(s * N, (s + 1) * N), k * N);
    }
    weight.fill(1);
  };
  for (let i = 0; i < N; i++) {
    let sum = 0;
    let squares = 0;
    for (let s = 0; s < many; s++) {
      const p = chances[reach[s * T + tree[i]] * N + i] * (lacks[s * N + i] ? LOOSE : 1);
      const all = p * yes[i] + (1 - p) * no[i];
      if (random() * all < p * yes[i]) flip(s * N, i, 1);
      weight[s] *= all;
      sum += weight[s];
      squares += weight[s] ** 2;
    }
    if ((sum * sum) / squares < many / 2) renew();
    else for (let s = 0; s < many; s++) weight[s] /= sum;
  }
  renew();

  const w = new Float64Array(STEPS);
  const was = new Uint8Array(N);
  /** How well the readings of other subjects fit to what a set holds of this one. */
  const outside = (s: number, k: number) => {
    let p = 1;
    for (const u of abroad[k]) {
      const c = chances[reach[s * T + tree[u]] * N + u] * (lacks[s * N + u] ? LOOSE : 1);
      p *= sets[s * N + u] ? c : 1 - c;
    }
    return p;
  };
  const shake = () => {
    for (let s = 0; s < many; s++) {
      const at = s * N;
      const r = s * T;
      for (let k = 0; k < T; k++) {
        // The subject as a whole: drawn anew as in the beginning, and taken if it fits better, or by chance.
        const own = members[k];
        const t0 = reach[r + k];
        let ratio = 1 / outside(s, k);
        for (const i of own) {
          const c = chances[t0 * N + i] * (lacks[at + i] ? LOOSE : 1);
          ratio /= c * yes[i] + (1 - c) * no[i];
          was[i] = sets[at + i];
        }
        const t1 = draw(far[k], total[k]);
        reach[r + k] = t1;
        for (const i of own) {
          const c = chances[t1 * N + i] * (lacks[at + i] ? LOOSE : 1);
          const all = c * yes[i] + (1 - c) * no[i];
          flip(at, i, random() * all < c * yes[i] ? 1 : 0);
          ratio *= all;
        }
        if (random() >= ratio * outside(s, k)) {
          reach[r + k] = t0;
          for (const i of own) flip(at, i, was[i]);
        }
      }
      for (let i = 0; i < N; i++) {
        const p = chances[reach[r + tree[i]] * N + i] * (lacks[at + i] ? LOOSE : 1);
        let have = p * yes[i];
        let not = (1 - p) * no[i];
        const mine = sets[at + i] ? 0 : 1;
        const up = above[i];
        for (let u = 0; u < up.length; u++) {
          const k = up[u];
          // Without the others it does not matter whether this one is there.
          if (lacks[at + k] !== mine) continue;
          const c = chances[reach[r + tree[k]] * N + k];
          have *= sets[at + k] ? c : 1 - c;
          not *= sets[at + k] ? c * LOOSE : 1 - c * LOOSE;
        }
        flip(at, i, random() * (have + not) < have ? 1 : 0);
      }
      for (let k = 0; k < T; k++) {
        w.fill(0);
        for (const i of members[k]) {
          const row = (i * 4 + (sets[at + i] ? 2 : 0) + (lacks[at + i] ? 0 : 1)) * STEPS;
          for (let t = 0; t < STEPS; t++) w[t] += logs[row + t];
        }
        let most = -Infinity;
        for (let t = 0; t < STEPS; t++) if (w[t] > most) most = w[t];
        let sum = 0;
        for (let t = 0; t < STEPS; t++) sum += w[t] = Math.exp(w[t] - most) * far[k][t];
        reach[r + k] = draw(w, sum);
      }
    }
  };
  for (let k = 0; k < SHAKES; k++) shake();

  const read = learned.flatMap((es, i) => (es.length ? [i] : []));
  const after = nodes.map((_, i) => [true, false].map((h) => learned[i].reduce((p, e) => p * chance(e, h), 1)));
  for (let s = 0; s < many; s++)
    for (const i of read) {
      // Whoever had it before has it still; otherwise the reading brought it or did not.
      const p = sets[s * N + i] ? 0.97 : TAKES[lacks[s * N + i] ? 0 : 1];
      const have = p * after[i][0];
      flip(s * N, i, random() * (have + (1 - p) * after[i][1]) < have ? 1 : 0);
    }
  const held = nodes.map(() => 0);
  const edge = nodes.map(() => 0);
  for (let s = 0; s < many; s++)
    for (let i = 0; i < N; i++) {
      if (sets[s * N + i]) held[i] += 1 / many;
      else if (!lacks[s * N + i]) edge[i] += 1 / many;
    }
  return { nodes, sets, many, held, edge };
}

const bits = (p: number) => (p <= 0 || p >= 1 ? 0 : -p * Math.log2(p) - (1 - p) * Math.log2(1 - p));
/** How much is not known about where the edge runs, in yes-or-no questions; `among` says which readings matter. */
export const doubt = (b: Belief, among?: boolean[]) => b.edge.reduce((a, p, i) => a + (among && !among[i] ? 0 : bits(p)), 0);

/** For each reading that is `open`, by how much a question about it would lessen the doubt about the edge, on the average. */
export function gains(b: Belief, guess: number[], open?: boolean[], among?: boolean[], hard?: (1 | 2 | 3 | undefined)[]): number[] {
  const N = b.nodes.length;
  const asked = b.nodes.flatMap((_, i) => (!open || open[i] ? [i] : []));
  // together[i][v]: how many sets hold i and have v on the edge.
  const together = Array.from({ length: N }, (_, i) => (!open || open[i] ? new Float64Array(N) : null));
  for (let s = 0; s < b.many; s++) {
    const at = s * N;
    const on: number[] = [];
    for (let v = 0; v < N; v++) if (!b.sets[at + v] && (!among || among[v]) && b.nodes[v].needs.every((j) => b.sets[at + j])) on.push(v);
    for (const i of asked) if (b.sets[at + i]) for (const v of on) together[i]![v] += 1 / b.many;
  }
  const before = doubt(b, among);
  return b.nodes.map((_, i) => {
    const with_ = together[i];
    if (!with_) return 0;
    let after = 0;
    for (const answer of ["right", "wrong", "unsure"] as const) {
      const yes = chance({ of: i, answer, guess: guess[i], hard: hard?.[i] }, true);
      const no = chance({ of: i, answer, guess: guess[i], hard: hard?.[i] }, false);
      const p = b.held[i] * yes + (1 - b.held[i]) * no;
      let left = 0;
      for (let v = 0; v < N; v++) if (!among || among[v]) left += bits((with_[v] * yes + (b.edge[v] - with_[v]) * no) / p);
      after += p * left;
    }
    return before - after;
  });
}

/** Questions asked at least and at most, unless a page wants fewer, and the least that the best one must tell. */
export const FEWEST = 6;
export const MOST = 16;
export const LITTLE = 0.12;

export interface Asking {
  /** The readings that matter here; all, if it is left out. */
  among?: boolean[];
  hard?: (1 | 2 | 3 | undefined)[];
  fewest?: number;
  most?: number;
  /** Where the first question comes from: the subject that the reader named. */
  first?: boolean[];
}
/** So probable must it be that the reader has what the first question is about. */
const KNOWN = 0.5;
/** The reading to ask about next, or null when it is time to stop. `open` says which can still be asked about. */
export function ask(b: Belief, open: boolean[], guess: number[], asked: number, { among, hard, fewest = FEWEST, most = MOST, first }: Asking = {}): number | null {
  if (asked >= most) return null;
  // What tells most may lie in another subject, or far above what they said, and the first question should show that they were heard.
  if (!asked && first) {
    const own = b.held.map((h, i) => (open[i] && first[i] ? h : -1));
    // Where nothing is so probable, what is most so.
    const least = Math.min(KNOWN, Math.max(...own));
    if (least >= 0) open = own.map((h) => h >= least);
  }
  const g = gains(b, guess, open, among, hard);
  let best = -1;
  open.forEach((o, i) => {
    if (o && (best < 0 || g[i] > g[best])) best = i;
  });
  return best < 0 || (asked >= fewest && g[best] < LITTLE) ? null : best;
}

export interface Wish {
  /** For each reading, what it is worth beside the others: 1 is usual. */
  worth: number[];
  /** Readings set aside for now. */
  not?: Set<number>;
}
/** The readings that can be read with profit now, the best first: what they need is probably there, and they are probably not. */
export function proposals(b: Belief, { worth, not }: Wish): number[] {
  const left = b.nodes.map((_, i) => i).filter((i) => !not?.has(i) && b.held[i] < 0.6 && b.edge[i] > 0.05);
  // Before much is known, nothing may be probable enough. Then the most probable is still the best guess.
  const good = left.filter((i) => b.edge[i] > 0.25);
  return (good.length ? good : left).sort((x, y) => b.edge[y] * worth[y] - b.edge[x] * worth[x]);
}

/** How many readings stand on each one, directly or through others. */
export function opens(nodes: Node[]): number[] {
  const below = nodes.map(() => new Set<number>());
  nodes.forEach((n, i) => n.needs.forEach((j) => [j, ...below[j]].forEach((k) => below[i].add(k))));
  return nodes.map((_, i) => below.filter((s) => s.has(i)).length);
}

export const DAY = 86_400_000;
/** Days until a reading is asked about again, after one, two, three … good answers on different days. */
export const REST = [3, 10, 30, 90, 240];
/** The same between two of them, for a part of a good answer. */
const rest = (good: number) => {
  const x = Math.min(good, REST.length) - 1;
  const i = Math.floor(x);
  return i + 1 < REST.length ? REST[i] * (REST[i + 1] / REST[i]) ** (x - i) : REST[i];
};
/**
 * What a good answer about a reading that stands on this one is worth beside a good answer about this one. In the
 * public answers of Junyi Academy it was 0.28, and work on unrelated things 0: docs/proposals/next/evidence.md.
 */
export const ABOVE = 0.25;

export interface Rest {
  /** Good answers on different days since the last one that was not, and parts for what stands on it. */
  good: number;
  last: number;
  due: number;
}
/**
 * When to come back to a reading, from its answers in order of time, or null if there is none. Good answers on one
 * day count once. After an answer that was not right it is tomorrow. `above` are the times of good answers about
 * readings that stand on it: they let it rest longer, and all of them together no more than one good answer does.
 */
export function restOf(answers: { answer: Answer; at: number }[], above: number[] = []): Rest | null {
  if (!answers.length) return null;
  let good = 0;
  let last = 0;
  for (const a of answers) {
    if (a.answer !== "right") good = 0;
    else if (!good || a.at - last > DAY / 2) good++;
    last = a.at;
  }
  if (good) good += Math.min(1, ABOVE * new Set(above.filter((t) => t > last).map((t) => Math.floor(t / DAY))).size);
  return { good, last, due: last + DAY * (good ? rest(good) : 1) };
}
export const comeBack = (answers: { answer: Answer; at: number }[], above?: number[]) => restOf(answers, above)?.due ?? null;
/** How probable it is that what was held then is still there: nine in ten when it is due, and slowly less after that. */
export const still = (r: Rest, now: number) => (r.good ? (1 + (0.2346 * Math.max(0, now - r.last)) / Math.max(DAY, r.due - r.last)) ** -0.5 : 1);
