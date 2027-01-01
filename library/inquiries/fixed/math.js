// The mathematics of the pieces, without a page.
export const PHI = (1 + Math.sqrt(5)) / 2;
const show = (x, d = 5) => (x === Infinity || Math.abs(x) > 1e9 ? "∞" : x.toFixed(d).replace("-", "−"));
export { show };

// strip: folds from the right (R) and from the left (L)
export const fold = (x, side) => (side === "R" ? (x + 1) / 2 : x / 2);
/** The row of folds that leads from p/n back to p/n, for an odd n. */
export function rowOf(p, n) {
  let q = p, row = "";
  do {
    const d = 2 * q;
    row = (d > n ? "R" : "L") + row;
    q = d > n ? d - n : d;
  } while (q !== p);
  return row;
}
/** The mark as an exact fraction [numerator, denominator]: it begins at a hundredth, and a fold from the right always leads to the right half. */
const exactMark = (way) => way.slice(1).reduce(([a, b], x) => [x >= 0.5 ? a + b : a, 2n * b], [BigInt(Math.round(way[0] * 100)), 100n]);
/** A mark in five decimals. After foldings it is never at an edge, so a rounded 0 or 1 is told by a bound. */
const markAt = (x, [a, b]) => (x < 5e-6 ? "less than $0.00001$ from the left edge, but not on it" : x > 1 - 5e-6 ? "less than $0.00001$ from the right edge, but not on it" : `at ${(a * 100000n) % b === 0n ? "" : "about "}$${x.toFixed(5)}$`);
export function stripWords(way, p, n) {
  const k = way.length - 1, d = Math.abs(way[k] - p / n), at = exactMark(way);
  const far = at[0] * BigInt(n) === at[1] * BigInt(p) ? `It is exactly at $\\frac{${p}}{${n}}$.` : `From $\\frac{${p}}{${n}}$ it is ${d < 5e-6 ? "less than $0.00001$" : `about $${d.toFixed(5)}$`} away.`;
  return `${k ? `After ${k === 1 ? "one fold" : `${k} folds`} the` : "The"} mark is ${markAt(way[k], at)}. ${far}`;
}

// ladder: x → 1 + 1/x
/** The error is never 0, since every number of the table is a fraction. */
export const errorWords = (e) => (Math.abs(e) < 5e-8 ? "≈ 0" : show(e, 7));
export const step = (x) => 1 + 1 / x;
export function ladder(x, n) {
  const rows = [{ x, factor: null }];
  for (let i = 0; i < n && rows.at(-1).x !== 0; i++) {
    const a = rows.at(-1).x, b = step(a);
    rows.push({ x: b, factor: -1 / (PHI * a) });
  }
  return rows;
}

// mill: x → a − 1/x on the circle, with ∞ at the top and 0 at the bottom
export const mill = (a, x) => (x === Infinity ? a : x === 0 ? Infinity : a - 1 / x);
export const angle = (x) => (x === Infinity ? Math.PI : 2 * Math.atan(x));
/** The new name: an angle for a turn, a number for a shift, a logarithm for a multiplication. */
export function name(a, x) {
  if (a < 2) {
    const th = Math.acos(a / 2);
    if (x === Infinity) return 0;
    const t = Math.atan2(Math.sin(th), x - Math.cos(th)); // cot t = (x − cos θ)/sin θ
    return 2 * t;
  }
  if (a === 2) return x === Infinity ? 0 : x === 1 ? Infinity : 1 / (x - 1);
  const p = (a + Math.sqrt(a * a - 4)) / 2;
  return x === Infinity ? 1 : (x - p) / (x - 1 / p);
}
/** The number in the mill. Only a true 0 is shown as 0, and only a true ∞ as ∞. */
const number = (x) => (x === Infinity ? "∞" : x && Math.abs(x) < 0.0005 ? `a ${x > 0 ? "positive" : "negative"} number less than $0.001$ away from $0$` : Math.abs(x) >= 1e6 ? `a ${x > 0 ? "positive" : "negative"} number more than $999999$ away from $0$` : `$${show(x, 3)}$`);
export function millWords(a, way) {
  const n = way.length - 1, x = way[n], at = `After ${n === 1 ? "one step" : `${n} steps`}: ${number(x)}. `;
  const back = n && way.findIndex((y, i) => i && (y === way[0] || Math.abs(angle(y) - angle(way[0])) < 1e-9));
  if (a < 2) return at + (back > 0 ? `After ${back} steps the walk was back at its beginning.` : `In the new names each step turns by about $${show((2 * Math.acos(a / 2) * 180) / Math.PI, 1)}°$.`);
  if (a === 2) return at + "In the new names each step goes one to the right.";
  const p = (a + Math.sqrt(a * a - 4)) / 2;
  return at + `One number, about $${show(p, 3)}$, pulls with a multiplier of about $${show(1 / p / p, 3)}$. Another, about $${show(1 / p, 3)}$, pushes with about $${show(p * p, 3)}$.`;
}

// field: friends who walk to the middle of the rope
export const middle = (P) => [0, 1].map((c) => P.reduce((s, p) => s + p[c], 0) / P.length);
export const walk = (P) => P.map((p, k) => [0, 1].map((c) => (p[c] + P[(k + 1) % P.length][c]) / 2));
/** The slanted pentagon A and the slanted star B with P = centre + A + B, for five friends. */
export function split(P) {
  const m = middle(P), Q = P.map((p) => [p[0] - m[0], p[1] - m[1]]), N = (k, c) => Q[(k + 4) % 5][c] + Q[(k + 1) % 5][c], r = Math.sqrt(5);
  return { A: Q.map((q, k) => [0, 1].map((c) => (PHI * q[c] + N(k, c)) / r)), B: Q.map((q, k) => [0, 1].map((c) => (q[c] / PHI - N(k, c)) / r)) };
}
export const size = (P) => Math.sqrt(P.reduce((s, p) => s + p[0] ** 2 + p[1] ** 2, 0));
/** A quotient of two sizes, with a bound in place of a row of zeros. */
const times = (q) => (q < 0.00005 ? "less than $0.0001$ times" : `$${q.toFixed(4)}$ times`);
const signals = (n) => (n === 1 ? "one signal" : `${n} signals`);
const spread = (P) => { const c = middle(P); return size(P.map((p) => [p[0] - c[0], p[1] - c[1]])); };
export function fieldWords(first, P, n) {
  if (!n) return "Pull the friends about, and then give the signal.";
  const a = spread(first), b = spread(P);
  return a < 1e-9 ? "One cannot tell the five places apart here." : `After ${signals(n)} the form is ${times(b / a)} as large as at the beginning.`;
}
export function partWords(P, n) {
  const { A, B } = split(P), [a, b] = [size(A), size(B)], w = n ? `After ${signals(n)}` : "At the beginning";
  if (a + b < 1e-9) return "One cannot tell the five places apart here.";
  if (a < 1e-4 * b) return `${w} the form looks like a slanted star. The pentagon is too small to be seen.`;
  return `${w} the star is ${times(b / a)} as large as the pentagon.${b < 0.01 * a ? " One hardly sees it any more." : ""}`;
}

// machine: decimals with a fixed number of digits, and exact fractions, both with whole numbers of any size
const abs = (n) => (n < 0n ? -n : n), gcd = (a, b) => (b ? gcd(b, a % b) : a);
const frac = (n, d) => { if (d < 0n) (n = -n), (d = -d); const g = gcd(abs(n), d) || 1n; return [n / g, d / g]; };
/** 111 − 1130/v + 3000/(vu), for fractions u (the one before) and v (the last). */
export const muller = ([a, b], [c, d]) => frac(111n * c * a - 1130n * d * a + 3000n * d * b, c * a);
/** Round a fraction to so many digits. */
export function round([n, d], digits) {
  if (!n) return [0n, 1n];
  let k = digits - (abs(n) / d).toString().length;
  const cut = (k) => {
    const up = k >= 0 ? abs(n) * 10n ** BigInt(k) : abs(n), low = k >= 0 ? d : d * 10n ** BigInt(-k);
    return (2n * up + low) / (2n * low);
  };
  while (cut(k).toString().length < digits) k++;
  while (cut(k).toString().length > digits) k--;
  const m = cut(k) * (n < 0n ? -1n : 1n);
  return k >= 0 ? frac(m, 10n ** BigInt(k)) : [m * 10n ** BigInt(-k), 1n];
}
export function decimal([n, d], places) {
  const t = 10n ** BigInt(places), m = (2n * abs(n) * t + d) / (2n * d), s = m.toString().padStart(places + 1, "0");
  return (n < 0n && m ? "−" : "") + s.slice(0, -places) + "." + s.slice(-places);
}
export function rows(digits, count) {
  const two = [2n, 1n], four = [-4n, 1n], out = [[two, two], [four, four]];
  while (out.length < count) {
    const [p, q] = out.slice(-2);
    out.push([round(muller(p[0], q[0]), digits), muller(p[1], q[1])]);
  }
  return out;
}
export function machineWords(all, digits) {
  const n = all.length - 1, far = ([a, b]) => Math.abs(Number(decimal(a, 6).replace("−", "-")) - Number(decimal(b, 6).replace("−", "-")));
  const first = all.findIndex((r) => far(r) > 0.5);
  if (first < 0) return `With ${digits} digits: up to the number ${n} the two agree to within one half.`;
  const v = Number(decimal(all[n][0], 6).replace("−", "-"));
  const full = (i) => all[i][0][0] === 100n && all[i][0][1] === 1n;
  const end = full(n) && full(n - 1) ? " The computer has had exactly $100$ twice in a row, and so it stays there." : Math.abs(v - 100) < 0.01 ? " Now the computer is within $0.01$ of $100$." : "";
  return `With ${digits} digits: the number ${first} is the first one where the two are more than one half apart.${end}`;
}

// game: rock, paper, scissors, year by year
export function year([x, y, z], w, h) {
  const a = w * z - y, b = w * x - z, c = w * y - x, m = 1 + h * (x * a + y * b + z * c), p = [(x * (1 + h * a)) / m, (y * (1 + h * b)) / m, (z * (1 + h * c)) / m], s = p[0] + p[1] + p[2];
  return p.map((v) => v / s);
}
export const product = ([x, y, z]) => x * y * z;
/** The factor of the sum of squares near the balance, for one year. */
export const near = (w, h) => { const k = h / (3 + h * (w - 1)); return 1 - k * (w - 1) + k * k * (w * w + w + 1); };
export function gameWords(way, more) {
  const n = way.length - 1, p = way[n], v = 27 * product(p), low = Math.min(...p), names = ["rock", "paper", "scissors"];
  const s = `Year ${n}: ${p.map((x, i) => `${names[i]} ${x < 0.0005 ? "less than $0.001$" : x >= 0.9995 ? "more than $0.999$, but less than $1$" : `$${x.toFixed(3)}$`}`).join(", ")}.`;
  const t = more ? ` The product is ${v < 0.0005 ? "less than $0.0005$" : `$${v.toFixed(4)}$`} times its largest value.` : "";
  return s + t + (more && v > 0.99995 ? " As far as one can see, the population is in balance." : low < 0.0005 ? ` There is hardly any ${names[p.indexOf(low)]} left.` : "");
}

// disc: z → λz + z²
export const angles = { "1/3": 1 / 3, "2/5": 2 / 5, golden: PHI - 1, root: Math.SQRT2 - 1 };
export function spin(alpha, r, n = 2000) {
  const [c, s] = [Math.cos(2 * Math.PI * alpha), Math.sin(2 * Math.PI * alpha)], out = [[r, 0]];
  for (let i = 0; i < n; i++) {
    const [x, y] = out.at(-1), z = [c * x - s * y + x * x - y * y, s * x + c * y + 2 * x * y];
    if (Math.hypot(...z) > 2) return { way: out, gone: i + 1 };
    out.push(z);
  }
  return { way: out, gone: 0 };
}
export function discWords({ way, gone }) {
  if (gone) return `After ${gone} ${gone === 1 ? "step" : "steps"} the walk is more than $2$ away from $0$, and it does not come back.`;
  const d = way.map(([x, y]) => Math.hypot(x, y)), low = Math.floor(1000 * Math.min(...d)) / 1000, high = Math.ceil(1000 * Math.max(...d)) / 1000;
  return `In ${way.length - 1} steps the distance from $0$ lay between $${low.toFixed(3)}$ and $${high.toFixed(3)}$. At the end it is about $${d.at(-1).toFixed(3)}$.`;
}
