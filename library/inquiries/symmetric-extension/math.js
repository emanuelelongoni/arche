// The mathematics of the pieces, without the page. Tested by check.mjs.
export const key = (x) => 1 - 1 / x;
export const show = (x, d = 3) => (Number.isFinite(x) ? (Math.abs(x) >= 1000 ? Math.round(x) : x.toFixed(d)) : "\\infty") + "";
/** The value of t³ − s t² + (s − 3) t + 1. */
export const T = (s, t) => t ** 3 - s * t * t + (s - 3) * t + 1;
/** The roots of T for a real s, from the star: below 0, between 0 and 1, above 1. */
export const rootsOf = (s) => {
  const th = Math.atan((2 * s - 3) / (3 * Math.sqrt(3))) / 3;
  return [0, 1, 2].map((k) => 0.5 + (Math.sqrt(3) / 2) * Math.tan(th + (k * Math.PI) / 3)).sort((a, b) => a - b);
};
const signed = (n, tail = "") => (n === 0 ? "" : ` ${n < 0 ? "-" : "+"} ${tail && Math.abs(n) === 1 ? "" : Math.abs(n)}${tail}`);
export const family = (s, v = "t") => `${v}^3${signed(-s, `${v}^2`)}${signed(s - 3, v)} + 1`;
export const rootsSay = (s, x) => `$${family(s)} = 0$. On the display: $${show(x, 4)}$. After the next press: $${show(key(x), 4)}$.`;

// buttons with four whole numbers ----------------------------------------------------
const gcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
/** One press with fractions p/q, q = 0 for infinity. */
export const pressOnce = ([a, b, c, d], [p, q]) => {
  let n = BigInt(a) * p + BigInt(b) * q, m = BigInt(c) * p + BigInt(d) * q;
  const g = gcd(n, m) || 1n;
  n /= g; m /= g;
  return m < 0n || (!m && n < 0n) ? [-n, -m] : [n, m];
};
const STARTS = [[5n, 7n], [3n, 11n], [13n, 5n]];
const same = ([p, q], [u, v]) => p === u && q === v;
/** What happens: {dead} or {row, home}: the first numbers and after how many of 60 presses one is back (0: not). */
export const run = (k) => {
  if (k[0] * k[3] === k[1] * k[2]) return { dead: true };
  const nothing = !k[1] && !k[2] && k[0] === k[3];
  const x = STARTS.find((v) => nothing || !same(pressOnce(k, v), v));
  const row = [x];
  let home = 0;
  for (let i = 1; i <= 60; i++) { const y = pressOnce(k, row.at(-1)); row.push(y); if (!home && same(y, x)) { home = i; if (i > 7) break; } }
  return { row, home };
};
export const fraction = ([p, q]) => {
  if (!q) return "\\infty";
  if (q === 1n) return `${p}`;
  if (`${p}`.length > 5 || `${q}`.length > 4) return show(Number((p * 1000000n) / q) / 1000000, 3);
  return `${p < 0n ? "-" : ""}\\tfrac{${p < 0n ? -p : p}}{${q}}`;
};
const side = (a, b) => {
  if (!a) return `${b}`;
  return `${a === 1 ? "" : a === -1 ? "-" : a}x${signed(b)}`;
};
export const button = ([a, b, c, d]) => (c || d !== 1 ? `\\frac{${side(a, b)}}{${side(c, d)}}` : side(a, b));
export const pressSay = (k) => {
  const r = run(k);
  if (r.dead) return "Here $ad - bc = 0$. This is no button, for the result does not depend on $x$.";
  const start = fraction(r.row[0]);
  return r.home ? `From $${start}$ one is back after $${r.home}$ ${r.home === 1 ? "press" : "presses"}.` : `From $${start}$ one is not back after $60$ presses.`;
};

// the star ---------------------------------------------------------------------------
export const STARS = {
  2: { p: 0, h: 1, word: "-\\frac1x" },
  3: { p: 0.5, h: Math.sqrt(3) / 2, word: "1 - \\frac1x" },
  4: { p: 0, h: 1, word: "\\frac{1 + x}{1 - x}" },
  6: { p: 0, h: Math.sqrt(3), word: "\\frac{3 + 3x}{3 - x}" },
};
/** The numbers that the n lines meet, if one line stands at the angle deg from the vertical. Each comes from the one before by the button. */
export const met = (n, deg) => {
  const { p, h } = STARS[n], step = n === 3 ? -180 / n : 180 / n;
  return Array.from({ length: n }, (_, i) => { const a = (((deg + i * step) % 180) + 180) % 180; return a === 90 ? Infinity : p + h * Math.tan((a * Math.PI) / 180); });
};
export const starSay = (n, deg) => `The lines meet $${met(n, deg).map((x) => show(x, 2)).join(",\\ ")}$. The button that leads from each to the next is $${STARS[n].word}$.`;

// six numbers on a circle ------------------------------------------------------------
/** The place of x on the circle as an angle from the lowest point. */
export const angle = (x) => (x === Infinity ? Math.PI : 2 * Math.atan((2 * x - 1) / Math.sqrt(3)));
export const fromAngle = (deg) => 0.5 + (Math.sqrt(3) / 2) * Math.tan((deg * Math.PI) / 360);
export const six = (x) => [[x, 1 - 1 / x, 1 / (1 - x)], [1 - x, 1 / x, x / (x - 1)]];
export const sumOf = (x) => x + (1 - 1 / x) + 1 / (1 - x);
export const sixSay = (x) => {
  const [a, b] = six(x), s = sumOf(x);
  return `$${a.map((v) => show(v, 2)).join(",\\ ")}$ have the sum $s = ${show(s, 2)}$, and $${b.map((v) => show(v, 2)).join(",\\ ")}$ have the sum $${show(3 - s, 2)}$. For all of them $s^2 - 3s + 9 = ${show(s * s - 3 * s + 9, 2)}$.`;
};

// primes that divide values ------------------------------------------------------------
export const TOP = 97;
export const isPrime = (n) => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
/** The remainders n modulo p with T(s, n) a multiple of p. */
export const solutions = (s, p) => Array.from({ length: p }, (_, n) => n).filter((n) => (((n ** 3 - s * n * n + (s - 3) * n + 1) % p) + p) % p === 0);
export const comes = (s, p) => solutions(s, p).length > 0;
export const bad = (s) => s * s - 3 * s + 9;
export const primesSay = (s, width) => `$n^3${signed(-s, "n^2")}${signed(s - 3, "n")} + 1$. The table has $${width}$ columns. Filled primes divide some value, the others up to $${TOP}$ divide none.`;

// a button made of squares -------------------------------------------------------------
const frac4 = (n, d) => { const g = (a, b) => (b ? g(b, a % b) : Math.abs(a)), q = g(n, d); return d / q === 1 ? `${n / q}` : `${n < 0 ? "-" : ""}\\tfrac{${Math.abs(n) / q}}{${d / q}}`; };
/** c for t = k/4, and the three roots in the order of the round. */
export const round3 = (k) => {
  const t = k / 4, c = -(t * t + t + 2), m = t * t + 2 * t + 3;
  const f = (x) => (x - t) * (x * x - m) + 1, far = 6, at = [];
  for (let i = 0; i < 12000; i++) {
    let lo = -far + i / 1000, hi = lo + 0.001;
    if (f(lo) === 0) { at.push(lo); continue; }
    if (f(lo) * f(hi) >= 0) continue;
    for (let j = 0; j < 60; j++) { const mid = (lo + hi) / 2; f(lo) * f(mid) <= 0 ? (hi = mid) : (lo = mid); }
    at.push((lo + hi) / 2);
  }
  const a = at.at(-1);
  return { t, c, m, f, roots: [a, a * a + c, (a * a + c) ** 2 + c] };
};
export const squareSay = (k) => {
  const { roots } = round3(k), whole = roots.every((x) => Math.abs(x * 4 - Math.round(x * 4)) < 1e-6);
  const c = frac4(-(k * k + 4 * k + 32), 16), path = roots.map((x) => (whole ? frac4(Math.round(x * 4), 4) : show(x, 3)));
  return `$t = ${frac4(k, 4)}$ and $c = ${c}$. The round is $${[...path, path[0]].join(" \\to ")}$.${whole ? " These three are fractions." : ""}`;
};
