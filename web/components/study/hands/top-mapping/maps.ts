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
  { name: "the flash", at: (t) => (x) => (x === 0 ? 0 : ridge(t, x)), everywhere: (t) => (t ? [-1, 1] : [0, 0]) },
];
export type Wish = { a: number; b: number; c: number; d: number; line: boolean };
/** Whether the picture at the time t sends the places from a to b, or the whole line, between the heights c and d. */
export function grants(i: number, t: number, { a, b, c, d, line }: Wish) {
  const film = FILMS[i];
  if (line) {
    const [lo, hi] = film.everywhere(t);
    return c < lo && hi < d;
  }
  const f = film.at(t);
  const places = [a, b];
  for (let k = 1; k < 80; k++) places.push(a + ((b - a) * k) / 80);
  // The places at which the pictures can have their greatest and least values.
  for (const p of i === 2 ? [t, -t] : i === 1 ? [-3, -2, -1, 0, 1, 2, 3].map((n) => Math.PI * (n + 0.5) - 3 * t) : []) if (p >= a && p <= b) places.push(p);
  return places.every((x) => c < f(x) && f(x) < d);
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
/** The greatest margin at x for the error e that serves for the first n functions of a family, on a grid of 4000 steps. */
export function margin(i: number, n: number, x: number, e: number) {
  const { f } = FAMILIES[i];
  const N = 4000;
  let best = 1;
  for (let k = 1; k <= n; k++) {
    const here = f(k, x);
    for (let s = 1; s <= best * N; s++) {
      const d = s / N;
      if ((x + d <= 1 && Math.abs(f(k, x + d) - here) >= e) || (x - d >= 0 && Math.abs(f(k, x - d) - here) >= e)) {
        best = d;
        break;
      }
    }
  }
  return best;
}

/** Euler's polygon with k steps for x′ = −2√x from the height 1, on the times from 0 to 2. */
export function polygon(k: number) {
  const out = [1];
  for (let i = 0; i < k; i++) out.push(out[i] - (4 / k) * Math.sqrt(Math.max(out[i], 0)));
  return out;
}
export const runsOut = (t: number) => Math.max(1 - t, 0) ** 2;
/** The greatest distance of the polygon from the solution, on a fine grid. */
export function apart(k: number) {
  const p = polygon(k);
  let most = 0;
  for (let j = 0; j <= 2000; j++) {
    const u = (j / 2000) * k;
    const i = Math.min(k - 1, Math.floor(u));
    most = Math.max(most, Math.abs(p[i] + (p[i + 1] - p[i]) * (u - i) - runsOut((2 * j) / 2000)));
  }
  return most;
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
