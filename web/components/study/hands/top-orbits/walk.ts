/** The tail and the cycle of a point under a step on whole numbers. */
export function walk(step: (x: number) => number, start: number) {
  const seen: number[] = [];
  const at = new Map<number, number>();
  let x = start;
  while (!at.has(x)) {
    at.set(x, seen.length);
    seen.push(x);
    x = step(x);
  }
  const t = at.get(x)!;
  return { tail: seen.slice(0, t), cycle: seen.slice(t) };
}

/** The division of k by m in a base: the remainders, and the digit that belongs to each. */
export function division(k: number, m: number, base: number) {
  const { tail, cycle } = walk((r) => (r * base) % m, k % m);
  const digit = (r: number) => Math.floor((r * base) / m);
  return { tail, cycle, before: tail.map(digit), block: cycle.map(digit) };
}

/** Where the points of an orbit are drawn, in a square of the size 460: the cycle on a circle, the tail as a curve that runs into its lowest point. */
export function rho(t: number, p: number) {
  const [x, y, r] = [260, 178, p === 1 ? 0 : 128];
  const cycle = Array.from({ length: p }, (_, i) => [x - r * Math.sin((2 * Math.PI * i) / p), y + r * Math.cos((2 * Math.PI * i) / p)]);
  const step = Math.min(74, 236 / Math.max(1, t));
  const tail = Array.from({ length: t }, (_, i) => [x - step * (t - i), y + r + 110 * ((t - i) / Math.max(t, 1.6)) ** 1.5]);
  return [...tail, ...cycle];
}

/** What the picture can tell about the end of the orbit of x under 1 − ax²: the number of points of the cycle, 0 if it looks endless, -1 if it runs away. */
export function endOf(a: number, x: number) {
  // Here a cycle is just about to double. The orbit comes near so slowly that no number of steps would show it.
  if (Math.abs(a - 0.75) < 1e-9) return { p: 1, at: [2 / 3] };
  if (Math.abs(a - 1.25) < 1e-9) return { p: 2, at: [(1 + Math.SQRT2) / 2.5, (1 - Math.SQRT2) / 2.5] };
  const step = (v: number) => 1 - a * v * v;
  for (let i = 0; i < 40000; i++) {
    x = step(x);
    if (Math.abs(x) > 4) return { p: -1, at: [] as number[] };
  }
  const at = [x];
  for (let i = 1; i <= 400; i++) at.push(step(at[i - 1]));
  for (let p = 1; p <= 32; p++) if (at.slice(p, p + 64).every((v, i) => Math.abs(v - at[i]) < 1e-6)) return { p, at: at.slice(0, p) };
  return { p: 0, at };
}

/** The point at the height 1 is carried down to 1/(n+1) and round by 1 + 1/2 + … + 1/n turns. */
export const carried = (n: number) => {
  let h = 0;
  for (let k = n; k >= 1; k--) h += 1 / k;
  return h;
};

/** One step of the two means. */
export const means = ([u, v]: [number, number]): [number, number] => [(u + v) / 2, (2 * u * v) / (u + v)];

/** One step at the round table: with the right neighbour, or with both neighbours and without oneself. */
export const table = (x: number[], both: boolean) => x.map((v, i) => (both ? (x.at(i - 1)! + x[(i + 1) % x.length]) / 2 : (v + x[(i + 1) % x.length]) / 2));

/** The binary digits 0 1 00 01 10 11 000 …: all words with at most m digits, one after another. */
export function allWords(m: number) {
  let s = "";
  for (let k = 1; k <= m; k++) for (let i = 0; i < 2 ** k; i++) s += i.toString(2).padStart(k, "0");
  return s;
}

/** The number whose binary digits stand in s from the place n + 1 on. */
export const from = (s: string, n: number) => {
  let v = 0;
  for (let i = Math.min(s.length, n + 40) - 1; i >= n; i--) v = (v + Number(s[i])) / 2;
  return v;
};

/** The orbit of k/q under doubling, or under a turn by turn/q, computed with whole numbers. */
export function exact(k: bigint, q: bigint, n: number, turn?: bigint) {
  const o = [k % q];
  while (o.length <= n) o.push((turn === undefined ? 2n * o[o.length - 1] : o[o.length - 1] + turn) % q);
  return o;
}

/** The distance on the circle between two members of ℤ/q, as a part of the whole. */
export function apart(a: bigint, b: bigint, q: bigint) {
  const d = (((a - b) % q) + q) % q;
  const e = d < q - d ? d : q - d;
  return Number((e * 10n ** 24n) / q) / 1e24;
}

/** The numbers nb without their whole parts, for |n| ≤ N, in order: the return times within one second if 1 and b are return times. */
export function returns(b: number, N: number) {
  const t: number[] = [];
  for (let n = -N; n <= N; n++) {
    const v = n * b - Math.floor(n * b + 1e-9);
    if (!t.some((u) => Math.abs(u - v) < 1e-7)) t.push(Math.max(0, v));
  }
  return t.sort((x, y) => x - y);
}
