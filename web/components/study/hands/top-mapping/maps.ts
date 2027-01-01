/** The mathematics of the tools on spaces of maps. */
export type Fn = (x: number) => number;

/** The bright spot that runs to the edge, 2tx/(t² + x²), and the same spot fading like √x. */
export const ridge = (t: number, x: number) => (t === 0 ? 0 : (2 * t * x) / (t * t + x * x));
export const fading = (t: number, x: number) => Math.sqrt(x) * ridge(t, x);
const LOW = 2 - Math.sqrt(3);
/** The answer of a pixel for the brightness ½: places from v to w (v belongs to them only if it is 0) and times below until. Null if there is none. */
export function form(fades: boolean, x: number): { v: number; w: number; until: number } | null {
  if (x === 0) return fades ? { v: 0, w: 0.25, until: 1 } : null;
  return { v: x / 2, w: 1, until: (LOW * x) / 2 };
}
/** Whether the places of the forms cover the whole strip from 0 to 1. */
export function covers(forms: { v: number; w: number }[]) {
  if (!forms.some((f) => f.v === 0)) return false;
  let end = 0;
  for (const f of [...forms].sort((a, b) => a.v - b.v)) if (f.v < end || f.v === 0) end = Math.max(end, f.w);
  return end >= 1;
}

export const FILMS: { name: string; at: (t: number) => Fn; everywhere: (t: number) => [number, number] }[] = [
  { name: "the turning line t x", at: (t) => (x) => t * x, everywhere: (t) => (t ? [-Infinity, Infinity] : [0, 0]) },
  { name: "the wave sin(x + 3 t)", at: (t) => (x) => Math.sin(x + 3 * t), everywhere: () => [-1, 1] },
  { name: "the flash (not a film)", at: (t) => (x) => (x === 0 ? 0 : ridge(t, x)), everywhere: (t) => (t ? [-1, 1] : [0, 0]) },
];
export type Wish = { a: number; b: number; c: number; d: number; line: boolean };
/** Less by more than 1e-13, so that the rounding of the machine at an equality does not count as less. A test checks for the settings of the tool, with times from −1 to 1 in steps of 1/200, places from −4 to 4 and heights from −3 to 3 in steps of 1/10, that a value at an end is equal to a height up to 1e-15 or differs from it by more than 1e-7. */
const less = (p: number, q: number) => q - p > 1e-13;
/** The whole numbers n for which first + n · step lies between from and to. */
const steps = (first: number, step: number, from: number, to: number) => {
  const n = Math.ceil((from - first) / step);
  return Array.from({ length: Math.max(0, Math.floor((to - first) / step) - n + 1) }, (_, k) => n + k);
};
/** Whether the picture at the time t sends the places from a to b, or the whole line, between the heights c and d. */
export function grants(i: number, t: number, { a, b, c, d, line }: Wish) {
  const film = FILMS[i];
  if (line) {
    const [lo, hi] = film.everywhere(t);
    return c < lo && hi < d;
  }
  const f = film.at(t);
  // The greatest and the least value are taken at an end, or at one of the places in the list below.
  const places = [a, b];
  for (const p of i === 2 ? [t, -t] : i === 1 ? steps(Math.PI / 2 - 3 * t, Math.PI, a, b).map((n) => Math.PI * (n + 0.5) - 3 * t) : []) if (p >= a && p <= b) places.push(p);
  return places.every((x) => less(c, f(x)) && less(f(x), d));
}

/** The times from −1 to 1 that grant a wish, as intervals without gaps, and whether the time 0 has granted neighbours before and after it. For the settings of the tool, with places and heights in steps of 1/10: the ends are machine numbers, and cuts closer than 1e-10 count as one. */
export function granted(i: number, wish: Wish) {
  const { a, b, c, d, line } = wish;
  // Between two neighbours in this list the answer cannot change: at its times a height is met at an end of the places, or the spot enters or leaves them.
  const cuts = [-1, 0, 1];
  if (!line)
    for (const p of [a, b])
      for (const v of [c, d]) {
        if (i === 0 && p) cuts.push(v / p);
        if (i === 1 && Math.abs(v) <= 1) for (const u of [Math.asin(v), Math.PI - Math.asin(v)]) for (const n of steps(u, 2 * Math.PI, p - 3, p + 3)) cuts.push((u + 2 * Math.PI * n - p) / 3);
        if (i === 2 && p) {
          cuts.push(p, -p);
          if (v && Math.abs(v) <= 1) cuts.push((p * (1 + Math.sqrt(1 - v * v))) / v, (p * (1 - Math.sqrt(1 - v * v))) / v);
        }
      }
  // Cuts that differ by the rounding of the machine only are one cut, and −1, 0 and 1 stay as they are.
  const at = [-1, 0, 1];
  for (const t of cuts) if (t > -1 && t < 1 && at.every((s) => Math.abs(s - t) > 1e-10)) at.push(t);
  at.sort((p, q) => p - q);
  const runs: [number, number][] = [];
  let [before, after] = [false, false];
  for (let k = 1; k < at.length; k++) {
    if (!grants(i, (at[k - 1] + at[k]) / 2, wish)) continue;
    if (at[k] === 0) before = true;
    if (at[k - 1] === 0) after = true;
    const last = runs[runs.length - 1];
    if (last && last[1] === at[k - 1] && grants(i, at[k - 1], wish)) last[1] = at[k];
    else runs.push([at[k - 1], at[k]]);
  }
  return { runs, zero: grants(i, 0, wish), before, after };
}

/** What a list of whole parts of 10 f allows at the place x, from … to, for functions that are nowhere steeper than 1. */
export function strip(list: number[], x: number): [number, number] {
  let [lo, hi] = [0, 1];
  list.forEach((n, i) => {
    const way = Math.abs(x - i / 10);
    lo = Math.max(lo, n / 10 - way);
    hi = Math.min(hi, (n + 1) / 10 + way);
  });
  return [lo, hi];
}
/** Put n in column i, and pull the neighbours along so that no two of them differ by more than 1. */
export function note(list: number[], i: number, n: number) {
  const out = list.slice();
  out[i] = Math.min(10, Math.max(0, n));
  for (let k = i + 1; k < out.length; k++) out[k] = Math.min(out[k - 1] + 1, Math.max(out[k - 1] - 1, out[k]));
  for (let k = i - 1; k >= 0; k--) out[k] = Math.min(out[k + 1] + 1, Math.max(out[k + 1] - 1, out[k]));
  return out;
}

export const FAMILIES: { name: string; f: (k: number, x: number) => number; most: number }[] = [
  { name: "xᵏ", f: (k, x) => x ** k, most: 60 },
  { name: "sin(k x) / k", f: (k, x) => Math.sin(k * x) / k, most: 60 },
  { name: "sin(2ʲ π x)", f: (k, x) => Math.sin(2 ** (k - 1) * Math.PI * x), most: 9 },
  { name: "√(x + 1/k)", f: (k, x) => Math.sqrt(x + 1 / k), most: 60 },
];
/** Heights that differ by at most this much count as equal. At the settings of the tool two different heights are much farther apart, and the rounding of the machine is smaller. The tests check both. */
export const SAME = 1e-13;
/** The places from 0 to 1 at which the kth function of a family has the value v. A value outside the range of the function has no such place. The ends 0 and 1 are tested by the value there, and only the places strictly between them come from the inverse. */
function places(i: number, k: number, v: number): number[] {
  const { f } = FAMILIES[i];
  const found = [0, 1].filter((y) => Math.abs(f(k, y) - v) <= SAME);
  const inside = (y: number) => {
    if (y > 0 && y < 1) found.push(y);
  };
  const waves = (height: number, w: number) => {
    if (Math.abs(v) > height + SAME) return;
    const a = Math.asin(Math.min(1, Math.max(-1, v / height)));
    for (let n = -1; 2 * Math.PI * n <= w + Math.PI; n++) {
      inside((a + 2 * Math.PI * n) / w);
      inside((Math.PI - a + 2 * Math.PI * n) / w);
    }
  };
  if (i === 0 && v > 0) inside(v ** (1 / k));
  if (i === 1) waves(1 / k, k);
  if (i === 2) waves(1, 2 ** (k - 1) * Math.PI);
  if (i === 3 && v > 0) inside(v * v - 1 / k);
  return found;
}
/** The greatest r such that all places closer than r to x serve for the error e and the first n functions of a family. Infinity if the whole interval serves. For the settings of the tool, with places in steps of 1/100 and errors in steps of 1/10: the radius is computed up to the rounding of the machine, and heights closer than SAME count as equal. A continuous function reaches the error for the first time at a place where it is met exactly, so the nearest such place decides. */
export function margin(i: number, n: number, x: number, e: number) {
  let best = Infinity;
  for (let k = 1; k <= n; k++) {
    const here = FAMILIES[i].f(k, x);
    for (const v of [here - e, here + e]) for (const y of places(i, k, v)) best = Math.min(best, Math.abs(y - x));
  }
  return best;
}

/** Euler's polygon with k equal steps for x′ = −2√max(x, 0) from the height 1, on the times from 0 to 2. */
export function polygon(k: number) {
  const out = [1];
  for (let i = 0; i < k; i++) out.push(out[i] - (4 / k) * Math.sqrt(Math.max(out[i], 0)));
  return out;
}
export const runsOut = (t: number) => Math.max(1 - t, 0) ** 2;
/** The greatest distance of the polygon from the solution. The solution is convex and the polygon is never above it, so on each step the distance is greatest at an end. */
export function apart(k: number) {
  return Math.max(...polygon(k).map((v, j) => Math.abs(v - runsOut((2 * j) / k))));
}

/** How far n turns by a tenths of a degree are from the start, in tenths of a degree. */
export const off = (a: number, n: number) => {
  const r = (a * n) % 3600;
  return Math.min(r, 3600 - r);
};
/** The first n ≥ 1 after which less than 360/q degrees are missing. */
export function back(a: number, q: number) {
  for (let n = 1; n <= q; n++) if (off(a, n) * q < 3600) return n;
  return 0;
}

const TURN = 2 * Math.PI;
/** Angles of the second friend; the first walks evenly once round. */
export const SECOND: { name: string; at: Fn }[] = [
  { name: "once, now ahead, now behind", at: (t) => TURN * t + 2 * Math.sin(TURN * t) },
  { name: "hardly moves", at: (t) => 1.1 * Math.sin(TURN * t) },
  { name: "twice", at: (t) => 2 * TURN * t },
];
/** The way along the shorter arc from one angle to another, between −π and π. */
export const shorter = (from: number, to: number) => {
  const d = (((to - from) % TURN) + TURN) % TURN;
  return d > Math.PI ? d - TURN : d;
};
export const cord = (from: number, to: number) => 2 * Math.abs(Math.sin((to - from) / 2));

/** The string on one nail with fractions as moments: the temperature at n + u, where `away` is the distance of the moment from √2/n. */
export const warmth = (u: number, away: number) => ((1 - 2 * Math.abs(u)) * Math.abs(u)) / (Math.abs(u) + away);

/** The widths that a reader may name on the loops 1, 2, 3, …, all of them at most 1/4. */
export const WIDTHS: { name: string; says: string; at: (c: number, n: number) => number }[] = [
  { name: "all alike", says: "c", at: (c) => c },
  { name: "c/n", says: "c/n", at: (c, n) => c / n },
  { name: "c/2ⁿ", says: "c/2ⁿ", at: (c, n) => c / 2 ** n },
];

/** The answer to a span |t| < r and widths: a loop, a place n + u inside the width, and a moment t with finitely many decimals. */
export function lateLoop(r: number, width: (n: number) => number) {
  const n = Math.floor(Math.SQRT2 / r) + 1;
  const u = width(n) / 2;
  const digits = Math.ceil(-Math.log10(u / 9));
  const t = Math.floor((Math.SQRT2 / n) * 10 ** digits) / 10 ** digits;
  return { n, u, t, digits, value: warmth(u, Math.SQRT2 / n - t) };
}
