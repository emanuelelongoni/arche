// The calculations behind the pieces, apart from drawing, so that check.mjs can test them.
export const many = (n, one, more) => `$${n}$ ${n === 1 ? one : more}`;
export const square = (n) => n >= 0 && Math.round(Math.sqrt(n)) ** 2 === n;
/** The primes in n, each as often as it occurs. */
export function primes(n) {
  const out = [];
  for (let p = 2; p * p <= n; p += p === 2 ? 1 : 2) while (n % p === 0) out.push(p), (n /= p);
  return n > 1 ? [...out, n] : out;
}
export const product = (list) => (list.length ? [...new Set(list)].map((p) => p + (list.filter((q) => q === p).length > 1 ? `^{${list.filter((q) => q === p).length}}` : "")).join(" \\cdot ") : "1");

/** Coefficients from low to high. */
export const times = (a, b) => a.reduce((s, u, i) => (b.forEach((v, j) => (s[i + j] = (s[i + j] ?? 0) + u * v)), s), []);
const divide = (a, b) => {
  const r = [...a], q = [];
  for (let i = a.length - b.length; i >= 0; i--) (q[i] = r[i + b.length - 1]), b.forEach((v, j) => (r[i + j] -= q[i] * v));
  return q;
};
const minus = (n) => [-1, ...Array(n - 1).fill(0), 1];
export const divisors = (n) => Array.from({ length: n }, (_, i) => i + 1).filter((d) => n % d === 0);
export const cyclotomic = (n) => divisors(n).slice(0, -1).reduce((f, d) => divide(f, cyclotomic(d)), minus(n));
export const value = (c, x) => c.reduceRight((s, a) => s * x + a, 0);
export const show = (c) => c.map((a, k) => a && `${a < 0 ? "-" : "+"}${Math.abs(a) === 1 && k ? "" : Math.abs(a)}${k ? "X" : ""}${k > 1 ? `^{${k}}` : ""}`).reverse().filter(Boolean).join("").replace(/^\+/, "");
/** The factors of X^n + 1 or X^n - 1. */
export const seams = (n, sign) => (sign > 0 ? divisors(2 * n).filter((d) => n % d) : divisors(n)).map(cyclotomic);
export const seamsSay = (n, x, sign) => {
  const k = seams(n, sign).length, v = x ** n + sign, p = primes(v).length;
  return `$${x}^{${n}} ${sign > 0 ? "+" : "-"} 1 = ${v}$. ${k === 1 ? "The polynomial does not come apart." : `The polynomial has $${k}$ factors.`} ${p === 0 ? "The number is $1$." : p === 1 ? "The number is a prime." : `The number is a product of $${p}$ primes.`}`;
};

/** X^2 + aX + 1 = (X + 1)^2 - (2 - a)X. */
export const PLUS = [{ a: 0, name: "X^2 + 1" }, { a: -1, name: "X^2 - X + 1" }, { a: 1, name: "X^2 + X + 1" }];
export const kind = (a, x) => (square((2 - a) * x) ? "seam" : primes(x * x + a * x + 1).length === 1 ? "prime" : "none");
export const plusSays = (a, x) => {
  const v = x * x + a * x + 1, s = Math.sqrt((2 - a) * x);
  return `At $X = ${x}$ the value is $${v}${kind(a, x) === "seam" ? ` = ${x + 1}^2 - ${s}^2 = ${x + 1 - s} \\cdot ${x + 1 + s}` : primes(v).length > 1 ? ` = ${product(primes(v))}` : ""}$${kind(a, x) === "prime" ? ", a prime" : ""}.`;
};

/** Families with a whole number t. `at` tells whether the polynomial comes apart. */
export const FAMILIES = [
  { name: "X^2 - t", at: square },
  { name: "X^3 - tX + 1", at: (t) => t === 0 || t === 2 },
  { name: "X^4 + t", at: (t) => square(-t) || (t > 0 && t % 4 === 0 && square(t / 4) && square(Math.sqrt(t / 4))) },
  { name: "X^2 - t^3 - 1", at: (t) => square(t ** 3 + 1) },
];
export const RANGE = Array.from({ length: 101 }, (_, i) => i - 50);
export const breakSays = (f) => `Between $-50$ and $50$ the polynomial comes apart for ${many(RANGE.filter(f.at).length, "value", "values")} of $t$.`;

/** X^2 + bX + c with b and c from -N to N. */
export const apart = (b, c) => square(b * b - 4 * c);
export const gridSays = (N) => {
  let k = 0;
  for (let b = -N; b <= N; b++) for (let c = -N; c <= N; c++) k += apart(b, c);
  return `Of $${(2 * N + 1) ** 2}$ polynomials ${many(k, "comes", "come")} apart, about $${Math.round((100 * k) / (2 * N + 1) ** 2)}\\%$.`;
};

/** Outlines, by their corners, anticlockwise from (0, 0). An arrow is [x, y, how many]. */
export const SHAPES = [
  { name: "First", corners: [[0, 0], [4, 0], [0, 6]] },
  { name: "Second", corners: [[0, 0], [3, 0], [0, 4]] },
  { name: "Third", corners: [[0, 0], [3, 0], [4, 1], [3, 3], [0, 2]] },
  { name: "Fourth", corners: [[0, 0], [3, 0], [4, 2], [1, 3]] },
];
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
export const arrows = (c) => c.map(([x, y], i) => {
  const [u, v] = c[(i + 1) % c.length], g = gcd(u - x, v - y);
  return [(u - x) / g, (v - y) / g, g];
});
export const sum = (a, take) => a.reduce(([x, y], [u, v], i) => [x + take[i] * u, y + take[i] * v], [0, 0]);
/** The corners of the way that `take[i]` arrows of each kind make. */
export const way = (a, take) => a.reduce((w, [u, v], i) => [...w, [w.at(-1)[0] + take[i] * u, w.at(-1)[1] + take[i] * v]], [[0, 0]]);
export const arrowsSay = (shape, take) => {
  const a = arrows(shape.corners), [x, y] = sum(a, take), n = take.reduce((s, k) => s + k, 0), all = a.reduce((s, k) => s + k[2], 0);
  if (n === 0 || n === all) return "All arrows lie in one heap. Move some of them.";
  return x || y ? "The two ways do not close." : "Both ways close. The outline is the sum of these two.";
};

/** Tables of letters. */
const row = (n, f) => Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => f(i, j)));
export const det = (m) => (m.length === 0 ? 1 : m[0].reduce((s, a, j) => s + (j % 2 ? -a : a) * det(m.slice(1).map((r) => r.filter((_, k) => k !== j))), 0));
const mod = (a, n) => ((a % n) + n) % n;
const signed = (l) => l.map((v) => (v < 0 ? `(${v})` : v)).join(" \\cdot ");
export const TABLES = [
  { name: "General", letters: 9, make: (v) => row(3, (i, j) => v[3 * i + j]), parts: () => null },
  { name: "Moved round, three", letters: 3, make: (v) => row(3, (i, j) => v[mod(j - i, 3)]), parts: ([a, b, c]) => [a + b + c, a * a + b * b + c * c - a * b - b * c - c * a] },
  { name: "Moved round, four", letters: 4, make: (v) => row(4, (i, j) => v[mod(j - i, 4)]), parts: ([a, b, c, d]) => [a + b + c + d, a - b + c - d, (a - c) ** 2 + (b - d) ** 2] },
  { name: "Mirrored with a minus", letters: 6, make: ([a, b, c, d, e, f]) => [[0, a, b, c], [-a, 0, d, e], [-b, -d, 0, f], [-c, -e, -f, 0]], parts: ([a, b, c, d, e, f]) => [a * f - b * e + c * d, a * f - b * e + c * d] },
  { name: "Powers", letters: 4, different: true, make: (v) => row(4, (i, j) => v[i] ** j), parts: (v) => v.flatMap((x, i) => v.slice(i + 1).map((y) => y - x)) },
];
export const tableSays = (t, v) => {
  const d = det(t.make(v)), p = t.parts(v), size = Math.abs(d);
  return `The determinant is $${d}${p ? ` = ${signed(p)}` : ""}$.${p ? "" : size > 1 && primes(size).length === 1 ? ` The number $${size}$ is a prime.` : ""}`;
};

/** The curve y^2 - (7 + m)y - 6x + mx^2 = 0: under each x two values of y, or none. */
export const SOLUTIONS = [-2, -1, 0, 3];
export const under = (m, x) => {
  const D = (7 + m) ** 2 - 4 * m * x * x + 24 * x;
  return D < -1e-9 ? null : [-1, 1].map((s) => (7 + m + s * Math.sqrt(Math.max(0, D))) / 2);
};
/** The places where the two values of y become equal. */
export const ends = (m) => {
  if (m === 0) return [-49 / 24];
  const D = 576 + 16 * m * (7 + m) ** 2;
  return D < 0 ? [] : [-1, 1].map((s) => (24 + s * Math.sqrt(D)) / (8 * m));
};
export const LINES = { "-1": "(y - x - 6)(y + x)", "-4": "(y - 2x - 3)(y + 2x)", "-9": "(y - 3x)(y + 3x + 2)" };
export const pencilSays = (m) => {
  const what = LINES[m] ? `two lines, $${LINES[m]} = 0$` : m === 0 ? "a parabola that lies on its side" : m === 1 ? "a circle" : m > 0 ? "an ellipse" : "a hyperbola";
  return `For $m = ${m}$ the curve is ${what}.`;
};
