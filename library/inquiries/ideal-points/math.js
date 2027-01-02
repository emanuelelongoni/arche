// The calculations behind the pieces, apart from drawing, so that check.mjs can test them.
export const many = (n, one, more) => `$${n}$ ${n === 1 ? one : more}`;
const mod = (a, p) => ((a % p) + p) % p;

/** Three witnesses. Each gives an answer to each function; the third thinks of the place -2. */
export const ASK = [
  { name: "$x$", f: (x) => x },
  { name: "$x^2$", f: (x) => x * x },
  { name: "$x - 1$", f: (x) => x - 1 },
  { name: "$|x|$", f: Math.abs },
  { name: "$\\sqrt{|x|}$", f: (x) => Math.sqrt(Math.abs(x)) },
  { name: "$|x| + x$", f: (x) => Math.abs(x) + x },
];
const sly = [1, 1, 0, -1, 1, 0];
export const WITNESSES = [
  { name: "First", answer: (i) => (ASK[i].f(1) + ASK[i].f(3)) / 2 },
  { name: "Second", answer: (i) => sly[i] },
  { name: "Third", answer: (i) => ASK[i].f(-2) },
];
export const HONEST = 2;
export const told = (v) => (Number.isInteger(v) ? `= ${v}` : `\\approx ${v.toFixed(2)}`);

/** Lines on which only some polynomials may be used: where the two functions put the place t. */
export const LINES = [
  { name: "$t^2 - 1, \\; t^3 - t$", at: (t) => [t * t - 1, t ** 3 - t], says: (t) => (Math.abs(t) === 1 ? "The other of the places $1$ and $-1$ gives the same point." : "No other place gives this point.") },
  { name: "$t^2, \\; t^3$", at: (t) => [t * t, t ** 3], says: () => "No other place gives this point." },
  { name: "$t^2, \\; t^4$", at: (t) => [t * t, t ** 4], says: (t) => (t === 0 ? "No other place gives this point." : `The place $${tidy(-t)}$ gives the same point.`) },
];
export const tidy = (x) => String(+x.toFixed(4));

/** The number from 0 to 1000 with given remainders for 7, 11 and 13. */
export const number = (a, b, c) => (715 * a + 364 * b + 924 * c) % 1001;

/** Polynomials on the map: zeros over each prime. The coefficients begin with the constant one. */
export const PRIMES = [2, 3, 5, 7, 11, 13, 17, 19];
export const CURVES = [
  { name: "$x^2 + 1$", c: [1, 0, 1] },
  { name: "$x - 7$", c: [-7, 1] },
  { name: "$2x - 1$", c: [-1, 2] },
  { name: "$x^2 - 2$", c: [-2, 0, 1] },
  { name: "$x^2 + x + 1$", c: [1, 1, 1] },
  { name: "$x^3 - 2$", c: [-2, 0, 0, 1] },
];
export const zeros = (c, p) => Array.from({ length: p }, (_, a) => a).filter((a) => mod(c.reduceRight((s, k) => mod(s * a + k, p), 0), p) === 0);
export function mapSays({ c }) {
  const counts = PRIMES.map((p) => zeros(c, p).length), none = PRIMES.filter((_, i) => !counts[i]);
  return `Zeros in the columns: $${counts.join(", ")}$. ${none.length ? `None over $${none.join(", ")}$.` : "Every column has one."}`;
}

/** Maps of the plane over the clock with p hours. */
export const MAPS = [
  { name: "$(x + y^2, y)$", f: (x, y) => [x + y * y, y] },
  { name: "$(x + y^2, y + (x + y^2)^2)$", f: (x, y) => [x + y * y, y + (x + y * y) ** 2] },
  { name: "$(x, xy)$", f: (x, y) => [x, x * y] },
  { name: "$(x^2 + y, y)$", f: (x, y) => [x * x + y, y] },
  { name: "$(x^3, y)$", f: (x, y) => [x ** 3, y] },
];
export const SWAPS = [
  { name: "$(-x, -y)$", f: (x, y) => [-x, -y] },
  { name: "$(y, x)$", f: (x, y) => [y, x] },
  { name: "$(1 - x, 1 - y)$", f: (x, y) => [1 - x, 1 - y] },
  { name: "$(y^2 - x, y)$", f: (x, y) => [y * y - x, y] },
  { name: "$(1 - x, x - x^2 - y)$", f: (x, y) => [1 - x, x - x * x - y] },
];
export const apply = (map, p, x, y) => map.f(x, y).map((v) => mod(v, p));
export function hits(map, p) {
  const h = Array(p * p).fill(0);
  for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) { const [u, v] = apply(map, p, x, y); h[u + p * v]++; }
  return h;
}
export function hitsSay(map, p) {
  const h = hits(map, p), missed = h.filter((v) => !v).length, twice = h.filter((v) => v > 1).length;
  return `$${p * p}$ points. ${twice ? `${many(twice, "is", "are")} reached more than once` : "None is reached twice"}, and ${missed ? `${many(missed, "is", "are")} not reached` : "none is missed"}.`;
}
export const fixed = (map, p) => {
  const out = [];
  for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) { const [u, v] = apply(map, p, x, y); if (u === x && v === y) out.push([x, y]); }
  return out;
};
export function swapSays(map, p) {
  const n = fixed(map, p).length;
  return `$${p * p}$ points, ${n ? `${many(n, "stays", "stay")} fixed` : "and none stays fixed"}. The others form ${many((p * p - n) / 2, "pair", "pairs")}.`;
}
