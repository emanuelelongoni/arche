// The step that a reader draws: a map of the numbers from 0 to 1 into themselves, made of short straight pieces.
// It is kept while the page is open, so that the proof further down can speak of it.

/** The number of pieces. */
export const N = 240;
export type Curve = number[];
export interface Own {
  curve: Curve;
  /** Which of the curves to begin with it is, or -1 for a drawn one. */
  given: number;
  /** Where the two walkers start. */
  a: number;
  b: number;
  steps: number;
}

export const clamp = (v: number, lo: number, hi: number) => Math.min(hi, Math.max(lo, v));
const sample = (f: (x: number) => number): Curve => Array.from({ length: N + 1 }, (_, i) => clamp(f(i / N), 0, 1));
export const GIVEN: Curve[] = [sample((x) => x / 2 + 0.25), sample(Math.cos), sample((x) => 4 * x * (1 - x))];

export const at = (c: Curve, x: number): number => {
  const i = Math.min(N - 1, Math.floor(x * N));
  const r = x * N - i;
  return c[i] * (1 - r) + c[i + 1] * r;
};
/** The places of a walk: the start and `n` more. */
export function walk(f: (x: number) => number, x: number, n: number): number[] {
  const out = [x];
  for (let i = 0; i < n; i++) out.push(f(out[i]));
  return out;
}
/** The least factor that serves for all pairs. For straight pieces it is the slope of the steepest one. */
export function steepest(c: Curve): { q: number; x: number } {
  let q = 0;
  let x = 0;
  for (let i = 0; i < N; i++) {
    const k = Math.abs(c[i + 1] - c[i]) * N;
    if (k > q + 1e-12) [q, x] = [k, (i + 0.5) / N];
  }
  return { q, x };
}
/** A place that the step leaves alone, by halving: the curve starts on or above the diagonal and ends on or below it. */
export function fixed(c: Curve): number {
  if (c[0] === 0) return 0;
  let [a, b] = [0, 1];
  for (let i = 0; i < 60; i++) {
    const m = (a + b) / 2;
    if (at(c, m) >= m) a = m;
    else b = m;
  }
  return a;
}
/** Rounded up to hundredths, so that it still serves as a factor. */
export const above = (v: number) => Math.ceil(v * 100 - 1e-9) / 100;

/** What one may say of a drawing: near the slope 1 it is too coarse to decide. */
export const verdict = (q: number): "yes" | "no" | "edge" => (q < 0.985 ? "yes" : q > 1.015 ? "no" : "edge");

/**
 * The curve of a drawn line. The last thing drawn above a place counts, the line goes on level to both edges,
 * and a trembling hand is smoothed. A line that is too short gives nothing.
 */
export function drawn(points: [number, number][]): Curve | null {
  const xs = points.map((p) => p[0]);
  if (!points.length || Math.max(...xs) - Math.min(...xs) < 0.08) return null;
  const y: (number | null)[] = Array(N + 1).fill(null);
  points.forEach(([x, v], i) => {
    const [x0, v0] = points[i - 1] ?? [x, v];
    const [a, b] = [Math.round(x0 * N), Math.round(x * N)];
    const d = Math.sign(b - a);
    for (let k = a; ; k += d) {
      y[k] = a === b ? v : v0 + ((v - v0) * (k - a)) / (b - a);
      if (k === b) break;
    }
  });
  const first = y.findIndex((v) => v !== null);
  const last = y.findLastIndex((v) => v !== null);
  let c = y.map((v, i) => (i < first ? y[first]! : i > last ? y[last]! : v!));
  for (let turn = 0; turn < 3; turn++)
    c = c.map((_, i) => {
      const near = c.slice(Math.max(0, i - 5), i + 6);
      return near.reduce((s, v) => s + v, 0) / near.length;
    });
  return c;
}

/** With so many decimals and a true minus sign. */
export const dec = (v: number, n = 2) => {
  const t = v.toFixed(n);
  return Number(t) === 0 ? (0).toFixed(n) : t.replace("-", "−");
};

/** The proof of the fixed point theorem for the reader's step: what each of its lines says there, "" where it says nothing new. */
export function ownInProof(o: Own): string[] {
  const f = (x: number) => at(o.curve, x);
  const { q: exact, x } = steepest(o.curve);
  const w = walk(f, o.a, 6);
  const c = Math.abs(w[1] - w[0]);
  const begin = `Yours, from ${dec(w[0])}: ${w.slice(1, 6).map((v) => dec(v, 3)).join(", ")}, …`;
  const says = verdict(exact);
  if (says === "no") return [begin, `Yours stops here. No q below 1 serves for all pairs, because two places near ${dec(x)} move apart.`];
  if (says === "edge") return [begin, "Yours stops here. The drawing is too coarse to give a q below 1."];
  const q = above(exact);
  const p = fixed(o.curve);
  const allowed = q ** 5 * c;
  return [
    begin,
    `Yours: q = ${dec(q)} and c = ${dec(c, 3)}. The step after x₅ has the length ${dec(Math.abs(w[6] - w[5]), 4)}, and ${dec(allowed, 4)} is allowed.`,
    `Yours: from x₅ on at most ${dec(allowed / (1 - q), 3)}. In truth ${dec(Math.abs(w[5] - p), 4)} is left to the goal.`,
    "",
    `Yours: p = ${dec(p, 3)}.`,
    "",
    `Yours: T(p) = ${dec(f(p), 3)}.`,
    "",
  ];
}

let own: Own = { curve: GIVEN[1], given: 1, a: 0.06, b: 0.93, steps: 1 };
const listeners = new Set<() => void>();
export const ownNow = () => own;
export const setOwn = (change: Partial<Own>) => {
  own = { ...own, ...change };
  listeners.forEach((l) => l());
};
export const onOwn = (l: () => void) => {
  listeners.add(l);
  return () => void listeners.delete(l);
};
