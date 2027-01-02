// The mathematics of the pieces, without a page.
export const mod = (a, n) => ((a % n) + n) % n;

/** The chances of the totals 2 … 12 and of the results 1 … 6, for an honest die and one with the weights w. */
export function dice(w) {
  const all = w.reduce((a, b) => a + b), total = Array(13).fill(0), hour = Array(7).fill(0);
  for (let a = 1; a <= 6; a++) for (let b = 1; b <= 6; b++) {
    const c = w[b - 1] / all / 6;
    total[a + b] += c;
    hour[a + b > 6 ? a + b - 6 : a + b] += c;
  }
  return { total: total.slice(2), hour: hour.slice(1) };
}

/** The points (x, y) modulo p with x² + y² = c. */
export const circle = (p, c) => {
  const s = [];
  for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) if ((x * x + y * y) % p === c) s.push([x, y]);
  return s;
};

/** One run of the shuffle: `chosen[i]` is the place with which the place i is exchanged. */
export const run = (chosen) => {
  const a = chosen.map((_, i) => i);
  chosen.forEach((j, i) => ([a[i], a[j]] = [a[j], a[i]]));
  return a;
};
/** All runs: `late` means that the place i chooses only among i, i + 1, … */
export const runs = (n, late) => {
  let all = [[]];
  for (let i = 0; i < n; i++) all = all.flatMap((r) => Array.from({ length: late ? n - i : n }, (_, k) => [...r, late ? i + k : k]));
  return all;
};
export const orders = (n) => runs(n, true).map((r) => run(r).join("")).sort();

export const OUTER = [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0];
/** How many fields match if the inner ring is turned by t. */
export const matches = (inner, t) => OUTER.filter((c, i) => c === inner[mod(i - t, 12)]).length;

export const P = 101, K = 33; // P = 3K + 2
export const inMiddle = (a) => mod(a, P) > K && mod(a, P) <= 2 * K + 1;
export const kept = (list, t) => list.filter((a) => inMiddle(a * t));

/** What the friend reads: the numbers of the squares with head, added without carrying. */
export const reads = (coins) => coins.reduce((s, c, i) => (c ? s ^ i : s), 0);

export const lies = (x) => x >= 40 && x < 50;
export const f = (x) => (37 * x) % 100;
export const says = (x) => (lies(x) ? (f(x) + 7 + 6 * (x - 40)) % 100 : f(x));
export const corner = (x, r) => mod(says((x + r) % 100) - says(r), 100);

/** Chords of the circle of radius 1 as [θ, p], by three rules, spread evenly and always the same. */
export function chord(rule, i) {
  const u = (0.5 + i * 0.7548776662466927) % 1, v = (0.5 + i * 0.5698402909980532) % 1;
  if (rule === "ends") {
    const a = 2 * Math.PI * u, b = 2 * Math.PI * v;
    return [(a + b) / 2, Math.cos((a - b) / 2)];
  }
  return [2 * Math.PI * u, rule === "distance" ? v : Math.sqrt(v)];
}
/** Of the lines that meet the circle round (x, y) with radius r: how many, and the share of those with a long chord there. */
export function seen(lines, x, y, r) {
  let all = 0, long = 0;
  for (const [t, p] of lines) {
    const d = Math.abs(p - x * Math.cos(t) - y * Math.sin(t));
    if (d < r) all++, d < r / 2 && long++;
  }
  return { all, share: long / all };
}

/** The border of a figure as many points round its middle; each has the width 1 except the square. */
export function figure(kind, n = 720) {
  const at = (a, r) => [r * Math.cos(a), r * Math.sin(a)];
  if (kind === "ring") return Array.from({ length: n }, (_, i) => at((2 * Math.PI * i) / n, 0.5));
  if (kind === "square") {
    const s = Math.PI / 4, c = [[-s / 2, -s / 2], [s / 2, -s / 2], [s / 2, s / 2], [-s / 2, s / 2]];
    return Array.from({ length: n }, (_, i) => { const k = Math.floor((4 * i) / n), t = (4 * i) / n - k, [p, q] = [c[k], c[(k + 1) % 4]]; return [p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])]; });
  }
  const R = 1 / Math.sqrt(3), c = [0, 1, 2].map((k) => at((2 * Math.PI * k) / 3, R));
  return Array.from({ length: n }, (_, i) => {
    const k = Math.floor((3 * i) / n), t = (3 * i) / n - k, [x, y] = c[k];
    const [dx, dy] = at((2 * Math.PI * k) / 3 + Math.PI - Math.PI / 6 + (t * Math.PI) / 3, 1);
    return [x + dx, y + dy];
  });
}
/** How often the figure, turned by a and with its middle at the height h, crosses the lines y = whole number. */
export function crossings(points, a, h) {
  const y = points.map(([x, z]) => Math.floor(h + x * Math.sin(a) + z * Math.cos(a)));
  return y.reduce((s, b, i) => s + Math.abs(b - y[(i + 1) % y.length]), 0);
}
