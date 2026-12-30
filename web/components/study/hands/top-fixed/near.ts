/** The orbit of x with n steps. */
export function orbit<T>(step: (x: T) => T, x: T, n: number) {
  const o = [x];
  while (o.length <= n) o.push(step(o[o.length - 1]));
  return o;
}

/** The number p from 0 to π/2 with a·cos p = p, and the slope of a·cos there. */
export function rest(a: number) {
  let [lo, hi] = [0, Math.PI / 2];
  for (let i = 0; i < 60; i++) {
    const m = (lo + hi) / 2;
    if (a * Math.cos(m) > m) lo = m;
    else hi = m;
  }
  return { p: lo, slope: -a * Math.sin(lo) };
}

/** Steps with the slope one at 0 that lose about c·x^(q+1). */
export const SLOW = [
  { name: "x − x²", step: (x: number) => x - x * x, q: 1, c: 1 },
  { name: "x − x³", step: (x: number) => x - x ** 3, q: 2, c: 1 },
  { name: "sin x", step: Math.sin, q: 2, c: 1 / 6 },
];

/** One step of a runner on the round track from 0 to 1. */
export const run = (x: number) => x + 0.5 * x * (1 - x);
/** The distance from the gate on the round track. */
export const toGate = (x: number) => Math.min(x, 1 - x);

/** By which factor (x/2 + ky, y/2) multiplies the length max(|x|, w|y|) at most. */
export const factor = (k: number, w: number) => 0.5 + k / w;

/** Which face the law x' = Ax has, from the trace and the determinant. */
export function face(T: number, D: number) {
  if (Math.abs(D) < 1e-9) return "border" as const;
  if (D < 0) return "saddle" as const;
  if (Math.abs(T) < 1e-9) return "centre" as const;
  return T * T < 4 * D - 1e-9 ? (T < 0 ? "focus in" : "focus out") : T < 0 ? "node in" : "node out";
}

/** The solution of x' = y, y' = −Dx + Ty from a point, in short pieces of time h, as long as it stays in the square of half width m. */
export function flow([x, y]: number[], T: number, D: number, h: number, n: number, m: number) {
  const v = (p: number[]) => [p[1], -D * p[0] + T * p[1]];
  const at = (p: number[], k: number[], s: number) => [p[0] + s * k[0], p[1] + s * k[1]];
  const way = [[x, y]];
  for (let i = 0; i < n; i++) {
    const p = way[way.length - 1];
    const a = v(p);
    const b = v(at(p, a, h / 2));
    const c = v(at(p, b, h / 2));
    const d = v(at(p, c, h));
    const next = [0, 1].map((j) => p[j] + (h / 6) * (a[j] + 2 * b[j] + 2 * c[j] + d[j]));
    if (Math.max(Math.abs(next[0]), Math.abs(next[1])) > m) break;
    way.push(next);
  }
  return way;
}

/** The dictionary that carries a step f on [0, 1] into halving, if on the first stair, from f(1) to 1, the middle gets the name v and the rest goes along two straight lines. */
export function names(f: (x: number) => number, back: (x: number) => number, v: number) {
  const a = f(1);
  const mid = (a + 1) / 2;
  return (x: number) => {
    if (x <= 0) return 0;
    let n = 0;
    while (x < a && n < 4000) {
      x = back(x);
      n++;
    }
    const first = x <= mid ? 0.5 + ((x - a) / (mid - a)) * (v - 0.5) : v + ((x - mid) / (1 - mid)) * (1 - v);
    return first * 2 ** -n;
  };
}

/** One step of the saddle, and after how many steps from (1, y) it is decided on which side one is thrown out. */
export const saddle = ([x, y]: number[]) => [x / 2, 2 * y + x * x];
export function decided(y: number, most = 60) {
  let p = [1, y];
  for (let n = 0; n <= most; n++) {
    if (p[1] >= 0) return { n, up: true };
    if (p[1] <= -p[0] * p[0]) return { n, up: false };
    p = saddle(p);
  }
  return null;
}

/** 2·4ⁿ times the distance from 1 after n steps t → √((1 + t)/2). The difference is computed without loss. */
export function stretched(t: number, n: number) {
  let e = 1 - t;
  for (let i = 0; i < n; i++) e = e / 2 / (1 + Math.sqrt(1 - e / 2));
  return 2 * 4 ** n * e;
}
