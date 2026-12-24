// What a reader probably has, from few answers, and what is worth doing next. No page and no store:
// only the calculation, so that it can be tested and simulated (scripts/simulate-placement.mjs). Why it is made
// so: docs/proposals/next/README.md.

/** A reading, and the places of the readings it needs. Whatever is needed stands earlier in the list. */
export interface Node {
  id: string;
  needs: number[];
}
export type Answer = "right" | "wrong" | "unsure";
export interface Evidence {
  /** The place of the reading. */
  of: number;
  answer: Answer;
  /** The chance to answer rightly without having it. */
  guess: number;
  /** Less than 1 where the answer says less, as on the page that has just explained it. */
  weight?: number;
}

/** How somebody who has a reading answers its questions. Somebody who has not guesses, or says so. */
const HELD = { right: 0.88, wrong: 0.08, unsure: 0.04 };
/** How often a reading is held although something it needs is not. The needs of the plan are advice, not logic. */
const LOOSE = 0.05;
/** Particles, and sweeps after each answer. */
const MANY = 1500;
const STEPS = 11;

const chance = (e: Evidence, held: boolean) => {
  const g = Math.min(0.6, Math.max(0.12, e.guess));
  const p = held ? HELD[e.answer] : e.answer === "right" ? g : (1 - g) / 2;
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

/** The length of the longest way to each reading, from 0 to 1. */
export function depths(nodes: Node[]): number[] {
  const d: number[] = [];
  nodes.forEach((n, i) => (d[i] = n.needs.length ? 1 + Math.max(...n.needs.map((j) => d[j])) : 0));
  const top = Math.max(1, ...d);
  return d.map((x) => x / top);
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

/**
 * Sets of readings that fit the answers. A set is likely when each reading in it stands on what it needs, and
 * when it reaches about as far as the reader said (`from`, 0 to 1). An answer changes the weights of the sets;
 * then the sets are drawn anew and shaken, so that they do not become all alike.
 */
export function believe(nodes: Node[], from: number, evidence: Evidence[], many = MANY): Belief {
  const N = nodes.length;
  const random = dice(20261224);
  const deep = depths(nodes);
  const above: number[][] = nodes.map(() => []);
  nodes.forEach((n, i) => n.needs.forEach((j) => above[j].push(i)));
  // chances[t][i]: reading i is held by somebody who has come as far as t and has what it needs.
  const chances = Array.from({ length: STEPS }, (_, t) => deep.map((d) => Math.min(0.96, Math.max(0.04, 1 / (1 + Math.exp(-7 * ((t / (STEPS - 1)) * 1.3 - 0.15 - d)))))));
  const far = Array.from({ length: STEPS }, (_, t) => Math.exp(-(((t / (STEPS - 1) - from) / 0.35) ** 2) / 2) + 0.05);
  const draw = (w: number[]) => {
    let x = random() * w.reduce((a, b) => a + b, 0);
    for (let i = 0; i < w.length; i++) if ((x -= w[i]) < 0) return i;
    return w.length - 1;
  };
  let sets = new Uint8Array(many * N);
  let reach = new Uint8Array(many);
  const stands = (at: number, i: number) => {
    for (const j of nodes[i].needs) if (!sets[at + j]) return false;
    return true;
  };
  for (let s = 0; s < many; s++) {
    reach[s] = draw(far);
    for (let i = 0; i < N; i++) sets[s * N + i] = random() < chances[reach[s]][i] * (stands(s * N, i) ? 1 : LOOSE) ? 1 : 0;
  }
  // What the answers so far say about each reading, as chances if it is held and if it is not.
  const says = nodes.map(() => [1, 1]);
  const w = far.slice();
  const shake = () => {
    for (let s = 0; s < many; s++) {
      const at = s * N;
      for (let i = 0; i < N; i++) {
        const p = chances[reach[s]][i] * (stands(at, i) ? 1 : LOOSE);
        let yes = p * says[i][0];
        let no = (1 - p) * says[i][1];
        for (const k of above[i]) {
          let others = true;
          for (const j of nodes[k].needs)
            if (j !== i && !sets[at + j]) {
              others = false;
              break;
            }
          const c = chances[reach[s]][k];
          const a = others ? c : c * LOOSE;
          const b = c * LOOSE;
          yes *= sets[at + k] ? a : 1 - a;
          no *= sets[at + k] ? b : 1 - b;
        }
        sets[at + i] = random() * (yes + no) < yes ? 1 : 0;
      }
      for (let t = 0; t < STEPS; t++) w[t] = far[t];
      for (let i = 0; i < N; i++) {
        const loose = stands(at, i) ? 1 : LOOSE;
        const h = sets[at + i];
        for (let t = 0; t < STEPS; t++) w[t] *= h ? chances[t][i] * loose : 1 - chances[t][i] * loose;
      }
      reach[s] = draw(w);
    }
  };
  const byReading = nodes.map((_, i) => evidence.filter((e) => e.of === i));
  byReading.forEach((es, i) => {
    if (!es.length) return;
    const yes = es.reduce((p, e) => p * chance(e, true), 1);
    const no = es.reduce((p, e) => p * chance(e, false), 1);
    says[i] = [yes, no];
    // Draw anew, evenly spaced, by the weights that the answers give.
    let total = 0;
    for (let s = 0; s < many; s++) total += sets[s * N + i] ? yes : no;
    const next = new Uint8Array(sets.length);
    const nextReach = new Uint8Array(many);
    let sum = 0;
    let s = -1;
    const start = random();
    for (let k = 0; k < many; k++) {
      const goal = ((k + start) / many) * total;
      while (s < many - 1 && sum <= goal) sum += sets[++s * N + i] ? yes : no;
      next.set(sets.subarray(s * N, (s + 1) * N), k * N);
      nextReach[k] = reach[s];
    }
    sets = next;
    reach = nextReach;
    shake();
  });
  shake();
  shake();
  const held = nodes.map(() => 0);
  const edge = nodes.map(() => 0);
  for (let s = 0; s < many; s++)
    for (let i = 0; i < N; i++) {
      if (sets[s * N + i]) held[i] += 1 / many;
      else if (stands(s * N, i)) edge[i] += 1 / many;
    }
  return { nodes, sets, many, held, edge };
}

const bits = (p: number) => (p <= 0 || p >= 1 ? 0 : -p * Math.log2(p) - (1 - p) * Math.log2(1 - p));
/** How much is not known about where the edge runs, in yes-or-no questions. */
export const doubt = (b: Belief) => b.edge.reduce((a, p) => a + bits(p), 0);

/** For each reading, by how much a question about it would lessen the doubt about the edge, on the average. */
export function gains(b: Belief, guess: number[]): number[] {
  const N = b.nodes.length;
  // together[i][v]: how many sets hold i and have v on the edge.
  const together = Array.from({ length: N }, () => new Float64Array(N));
  for (let s = 0; s < b.many; s++) {
    const at = s * N;
    const on: number[] = [];
    for (let v = 0; v < N; v++) if (!b.sets[at + v] && b.nodes[v].needs.every((j) => b.sets[at + j])) on.push(v);
    for (let i = 0; i < N; i++) if (b.sets[at + i]) for (const v of on) together[i][v] += 1 / b.many;
  }
  const before = doubt(b);
  return b.nodes.map((_, i) => {
    let after = 0;
    for (const answer of ["right", "wrong", "unsure"] as const) {
      const yes = chance({ of: i, answer, guess: guess[i] }, true);
      const no = chance({ of: i, answer, guess: guess[i] }, false);
      const p = b.held[i] * yes + (1 - b.held[i]) * no;
      let left = 0;
      for (let v = 0; v < N; v++) left += bits((together[i][v] * yes + (b.edge[v] - together[i][v]) * no) / p);
      after += p * left;
    }
    return before - after;
  });
}

/** A placement asks at least FEWEST and at most MOST, and stops when the best question would tell less than LITTLE. */
export const FEWEST = 6;
export const MOST = 16;
export const LITTLE = 0.12;

/** The reading to ask about next, or null when it is time to stop. `open` says which can still be asked about. */
export function ask(b: Belief, open: boolean[], guess: number[], asked: number): number | null {
  if (asked >= MOST) return null;
  const g = gains(b, guess);
  let best = -1;
  open.forEach((o, i) => {
    if (o && (best < 0 || g[i] > g[best])) best = i;
  });
  return best < 0 || (asked >= FEWEST && g[best] < LITTLE) ? null : best;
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
/**
 * When to come back to a reading, from its answers in order of time, or null if there is none. Good answers on one
 * day count once. After an answer that was not right it is tomorrow.
 */
export function comeBack(answers: { answer: Answer; at: number }[]): number | null {
  let good = 0;
  let last = 0;
  let due: number | null = null;
  for (const a of answers) {
    if (a.answer !== "right") good = 0;
    else if (!good || a.at - last > DAY / 2) good++;
    last = a.at;
    due = a.at + DAY * (good ? REST[Math.min(good, REST.length) - 1] : 1);
  }
  return due;
}
