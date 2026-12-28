// The calculations behind the pieces, apart from drawing, so that check.mjs can test them. Coefficients stand from low to high.
export const many = (n, one, more) => `$${n}$ ${n === 1 ? one : more}`;
const mod = (a, p) => ((a % p) + p) % p;
export const value = (c, x) => c.reduceRight((s, a) => s * x + a, 0);
export const show = (c) =>
  c.map((a, k) => a && `${a < 0 ? "-" : "+"}${Math.abs(a) === 1 && k ? "" : Math.abs(a)}${k ? "X" : ""}${k > 1 ? `^{${k}}` : ""}`).reverse().filter(Boolean).join("").replace(/^\+/, "") || "0";

/** The hidden polynomials. */
export const HIDDEN = [[5, 0, 12, 3], [2, 7, 0, 0, 1], [0, 14, 1, 11], [20, 0, 0, 3, 6]];

/** Digits of n in base b, from low to high. */
export const digits = (n, b) => {
  const out = [];
  for (; n > 0; n = Math.floor(n / b)) out.push(n % b);
  return out;
};

/** The square of c as polynomial, and what the pieces of `width` digits of the squared number show. */
export function long(c, width) {
  const X = 10 ** width, number = value(c, X), square = Array.from({ length: 2 * c.length - 1 }, (_, k) => c.reduce((s, a, i) => s + a * (c[k - i] ?? 0), 0));
  const cut = String(BigInt(number) ** 2n).padStart(width * square.length, "0"), pieces = [];
  for (let e = cut.length; e > 0; e -= width) pieces.push(cut.slice(Math.max(0, e - width), e));
  return { number, square, pieces, true: square.every((a, k) => a === +pieces[k]) && pieces.slice(square.length).every((x) => +x === 0) };
}
export const longSays = (c, width) => {
  const l = long(c, width);
  if (l.true) return "Each piece is a coefficient of the square.";
  const k = l.square.findIndex((a) => a >= 10 ** width);
  return `Not every piece is a coefficient. The square has the coefficient $${l.square[k]}$, and that does not fit into ${many(width, "digit", "digits")}.`;
};

/** Fractions a/b, the width of the places, and the list that one expects, from its first place on. */
const fib = [0, 1];
while (fib.length < 80) fib.push(fib.at(-1) + fib.at(-2));
export const FRACTIONS = [
  { a: 1, b: 98, width: 2, rule: (i) => 2 ** i, name: "the powers of $2$" },
  { a: 1, b: 9899, width: 2, rule: (i) => fib[i], name: "the Fibonacci numbers" },
  { a: 1, b: 998999, width: 3, rule: (i) => fib[i], name: "the Fibonacci numbers" },
  { a: 1, b: 9801, width: 2, rule: (i) => i, name: "the whole numbers" },
  { a: 1, b: 970299, width: 2, rule: (i) => (i * (i - 1)) / 2, name: "the numbers $1, 3, 6, 10, 15, \\dots$, the sums of the first whole numbers" },
];
export function pieces({ a, b, width }, n) {
  const out = [], X = 10 ** width;
  for (let r = a; out.length < n; r = (r * X) % b) out.push(Math.floor((r * X) / b));
  return out;
}
/** The first place where the fraction does not show the list. */
export const breaks = (f, n) => pieces(f, n).findIndex((x, i) => x !== f.rule(i));
export const breakSays = (f, n) => {
  const i = breaks(f, n), v = pieces(f, n)[i];
  return `One expects ${f.name}. The first wrong piece is $${String(v).padStart(f.width, "0")}$, in the place of $${f.rule(i)}$.`;
};

/** Two lines as polynomials on a clock with 101 hours. */
export const CLOCK = 101;
export const FIRST = "whoever asks must listen";
export const codes = (s) => [...s].map((c) => (c === " " ? 0 : c.charCodeAt(0) - 96));
export const finger = (s, a) => codes(s).reduceRight((v, c) => (v * a + c) % CLOCK, 0);
export const blind = (s, t) => Array.from({ length: CLOCK }, (_, a) => a).filter((a) => finger(s, a) === finger(t, a));
/** One letter changed, or two neighbours that differ exchanged. `at` is any number. */
export const change = (s, at, by) => {
  const i = at % s.length, c = codes(s)[i], d = (c + 1 + (by % 26)) % 27;
  return s.slice(0, i) + (d ? String.fromCharCode(96 + d) : " ") + s.slice(i + 1);
};
export const exchange = (s, at) => {
  for (let k = 0; k < s.length; k++) {
    const i = (at + k) % (s.length - 1);
    if (s[i] !== s[i + 1]) return s.slice(0, i) + s[i + 1] + s[i] + s.slice(i + 2);
  }
  return s;
};

/** How many throws of k dice have each remainder on division by n. */
export function remains(k, n) {
  let c = Array(n).fill(0);
  c[0] = 1;
  for (; k > 0; k--) c = c.map((_, r) => [1, 2, 3, 4, 5, 6].reduce((s, d) => s + c[mod(r - d, n)], 0));
  return c;
}
export const remainsSays = (k, n) => {
  const c = remains(k, n), lo = Math.min(...c), hi = Math.max(...c);
  return `${many(k, "die has", "dice have")} $${6 ** k}$ throws. ${lo === hi ? "All remainders occur equally often." : `The most frequent and the rarest remainder differ by ${many(hi - lo, "throw", "throws")}.`}`;
};

/** The way of a rational number under x^2 + k/16, exactly. Numbers are pairs [numerator, denominator]. */
const gcd = (a, b) => (b ? gcd(b, a % b) : a < 0n ? -a : a);
const reduce = (a, b) => {
  const g = gcd(a, b);
  return [a / g, b / g];
};
export function way(k, m, steps = 7) {
  const out = [reduce(BigInt(m), 4n)], [cn, cd] = [BigInt(k), 16n];
  while (out.length <= steps) {
    const [a, b] = out.at(-1), next = reduce(a * a * cd + cn * b * b, b * b * cd);
    const back = out.findIndex(([u, v]) => u === next[0] && v === next[1]);
    if (back >= 0) return { way: out, back };
    out.push(next);
  }
  return { way: out, back: -1 };
}
export const frac = ([a, b]) => (b === 1n ? `${a}` : `${a < 0n ? "-" : ""}\\frac{${a < 0n ? -a : a}}{${b}}`);
export const rule = (k) => `X^2${k ? ` ${k < 0 ? "-" : "+"} ${frac(reduce(BigInt(Math.abs(k)), 16n))}` : ""}`;
export const waySays = (k, m) => {
  const { way: w, back } = way(k, m), n = w.length - back;
  if (back === 0) return n === 1 ? "The number stays where it is." : `One is back after ${many(n, "step", "steps")}.`;
  if (back > 0) return `One does not come back to the beginning, but one gets into a circle of ${many(n, "number", "numbers")}.`;
  return "In the first seven steps no number occurs twice.";
};
/** The two polynomials that one gets from X^2 + c and X^3 + bX. */
export const compose = (c, b) => [(x) => (x ** 3 + b * x) ** 2 + c, (x) => (x * x + c) ** 3 + b * (x * x + c)];
export const orderSays = (c, b) => {
  const at = [0, 1, 2, 3].map((x) => compose(c, b).map((f) => f(x))), i = at.findIndex(([u, v]) => u !== v);
  return i < 0 ? "Now there is only one curve. The order does not matter." : `At $x = ${i}$ the first gives $${at[i][0]}$ and the second $${at[i][1]}$. So the order matters.`;
};

/** The plane over the clock with 5 hours. A point (x, y) has the number x + 5y. */
export const Q = 5;
export const DIRECTIONS = [[1, 0], [0, 1], [1, 1], [1, 2], [1, 3], [1, 4]];
export const lines = ([u, v]) => Array.from({ length: Q }, (_, s) => Array.from({ length: Q }, (_, t) => mod((u ? 0 : s) + t * u, Q) + Q * mod((u ? s : 0) + t * v, Q)));
/** For each direction a full line of the set, or none. */
export const full = (set) => DIRECTIONS.map((d) => lines(d).find((l) => l.every((p) => set.has(p))));
export const linesSays = (set) => {
  const n = full(set).filter(Boolean).length;
  return `${many(set.size, "point", "points")}, and whole lines in ${many(n, "direction", "directions")} of $6$.${n < 6 ? "" : set.size > 17 ? " It works with fewer." : " No smaller number is enough."}`;
};
export const SEVENTEEN = [0, 5, 10, 15, 20, 1, 6, 11, 16, 2, 7, 12, 13, 23, 9, 14, 19];

/** The cards 0 to 80 as four digits in base 3. */
export const card = (i) => [Math.floor(i / 27), Math.floor(i / 9) % 3, Math.floor(i / 3) % 3, i % 3];
export const third = (i, j) => card(i).reduce((s, a, k) => 3 * s + mod(-a - card(j)[k], 3), 0);
export const closed = (cards) => {
  const out = new Set(), l = [...cards];
  l.forEach((a, i) => l.slice(i + 1).forEach((b) => out.add(third(a, b))));
  return out;
};
export const TWENTY = [1, 3, 4, 6, 9, 15, 19, 25, 29, 35, 37, 44, 47, 51, 56, 62, 64, 71, 74, 78];
export const cardsSays = (cards) => {
  const open = 81 - cards.size - closed(cards).size;
  return `${many(cards.size, "card", "cards")} without a set. ${open ? `${many(open, "card", "cards")} could still be added.` : cards.size === 20 ? "Nothing can be added, and more than $20$ is impossible." : "Nothing can be added. Another beginning may give more."}`;
};
