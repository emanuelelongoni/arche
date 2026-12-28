// The calculations behind the pieces, apart from drawing, so that check.mjs can test them.
export const primes = (n) => {
  const out = [];
  for (let p = 2; p * p <= n; p++) while (n % p === 0) out.push(p), (n /= p);
  return n > 1 ? [...out, n] : out;
};
export const prime = (n) => primes(n).length === 1;
export const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
export const list = (l) => (l.length < 2 ? l.join("") : `${l.slice(0, -1).join(", ")} and ${l.at(-1)}`);

/** The world of the numbers 1, 1 + m, 1 + 2m and so on. */
export function splits(n, m, from = 2) {
  if (n === 1) return [[]];
  const out = [];
  for (let d = Math.max(from, 1 + m); d <= n; d++) if (n % d === 0 && d % m === 1 % m && whole(d, m)) out.push(...splits(n / d, m, d).map((r) => [d, ...r]));
  return out;
}
/** Cannot be split in that world. */
export const whole = (n, m) => {
  for (let d = 1 + m; d * d <= n; d++) if (d % m === 1 % m && n % d === 0) return false;
  return n > 1;
};
export const several = (m, count) => {
  const out = [];
  for (let n = 1 + m; out.length < count; n += m) if (splits(n, m).length > 1) out.push(n);
  return out;
};
export const worldSay = (n, m) => {
  const s = splits(n, m), l = [...new Set(s.map((r) => r.length))].sort((a, b) => a - b);
  return `$${n}$ can be split in $${s.length}$ ways, ${l.length === 1 ? `always into $${l[0]}$ factors` : `into $${list(l.map(String)).replace(" and ", "$ or $").replaceAll(", ", "$, $")}$ factors`}.`;
};

/** The kinds for the step m, how many of one kind give 1, and a number with splittings of two lengths. */
export const kinds = (m) => Array.from({ length: m }, (_, r) => r).filter((r) => gcd(r, m) === 1);
export const order = (r, m) => { let k = 1; for (let v = r; v !== 1; v = (v * r) % m) k++; return k; };
export const first = (r, m) => { for (let p = 2; ; p++) if (p % m === r && prime(p)) return p; };
export function uneven(m) {
  const k = kinds(m);
  if (k.length < 3) return null;
  const r = k.find((r) => order(r, m) > 2);
  if (r) {
    const n = order(r, m), p = first(r, m), q = first(k.find((s) => (r * s) % m === 1), m);
    return [Array(n).fill(p * q), [p ** n, q ** n]];
  }
  const [a, b] = k.filter((s) => s !== 1), t = [a, b, (a * b) % m].map((s) => first(s, m)), n = t[0] * t[1] * t[2];
  return [[n, n], t.map((p) => p * p)];
}
const power = (l) => [...new Set(l)].map((v) => (l.filter((w) => w === v).length > 1 ? `${v}^{${l.filter((w) => w === v).length}}` : v)).join(" \\cdot ");
export const tableSay = (m, r) => {
  const n = order(r, m), p = first(r, m), h = kinds(m).length, u = uneven(m);
  const a = n === 1 ? `Primes of the kind $1$, such as $${p}$, are there.` : `The prime $${p}$ has the kind $${r}$. It is missing, but $${p}^{${n}} = ${p ** n}$ is there.`;
  return `Step $${m}$: there are $${h}$ kinds. ${a} ${u ? `So lengths can differ: $${power(u[0])} = ${power(u[1])}$.` : "So the number of factors is fixed."}`;
};

/** How often each sum occurs, also beyond n. */
export const sums = (A, B, n) => {
  const c = Array(2 * n).fill(0);
  for (const a of A) for (const b of B) c[a + b]++;
  return c;
};
export const rulerSay = (A, B, n) => {
  const c = sums(A, B, n), twice = c.slice(0, n).filter((v) => v > 1).length, none = c.slice(0, n).filter((v) => v === 0).length, over = c.slice(n).some(Boolean);
  if (!twice && !none && !over) return "Each field is reached once.";
  const parts = [none && `$${none}$ ${none === 1 ? "field is" : "fields are"} not reached`, twice && `$${twice}$ ${twice === 1 ? "is" : "are"} reached more than once`, over && "some sums lie beyond the ruler"].filter(Boolean);
  const s = list(parts);
  return `${s[0].toUpperCase()}${s.slice(1)}.`;
};
export const good = (A, B, n) => { const c = sums(A, B, n); return c.every((v, i) => v === (i < n ? 1 : 0)); };

/** Ideals of the numbers a + bs with s = sqrt(-5), by a basis, and shortest numbers in them. */
export const LATTICES = [
  { name: "All", basis: [[1, 0], [0, 1]] },
  { name: "$2$", basis: [[2, 0], [0, 2]] },
  { name: "$1 + s$", basis: [[1, 1], [-5, 1]] },
  { name: "$2$ and $1 + s$", basis: [[2, 0], [1, 1]] },
  { name: "$3$ and $1 + s$", basis: [[3, 0], [1, 1]] },
  { name: "$7$ and $3 + s$", basis: [[7, 0], [3, 1]] },
];
export const size = ([a, b]) => a * a + 5 * b * b;
export const cell = ([v, w]) => v[0] * w[1] - v[1] * w[0];
export function points(basis, X, Y) {
  const out = [], [v, w] = basis;
  for (let i = -40; i <= 40; i++) for (let j = -40; j <= 40; j++) {
    const p = [i * v[0] + j * w[0], i * v[1] + j * w[1]];
    if (Math.abs(p[0]) <= X && Math.abs(p[1]) <= Y) out.push(p);
  }
  return out;
}
export function short(basis) {
  const all = points(basis, 12, 12).filter(size).sort((p, q) => size(p) - size(q) || q[0] - p[0] || q[1] - p[1]), v = all[0];
  return [v, all.find((w) => cell([v, w]) > 0)];
}
export const right = (basis) => { const [v, w] = short(basis); return size(w) === 5 * size(v); };
export const latticeSay = (l) => {
  const [v, w] = short(l.basis).map(size), n = Math.abs(cell(l.basis)), root = (a) => (Number.isInteger(Math.sqrt(a)) ? Math.sqrt(a) : `\\sqrt{${a}}`);
  if (n === 1) return "The cell is a rectangle with the sides $1$ and $\\sqrt{5}$. This is the right shape.";
  return `The cell is $${n}$ times as large as in the whole grid, its sides are $${root(v)}$ and $${root(w)}$. ${right(l.basis) ? "It is a rectangle with the right shape." : "It is not a rectangle. The shape is wrong."}`;
};

/** x^2 + k = y^3: what the argument with cubes a + bu finds, and what a search finds. */
export const LIMIT = 2000;
export function argument(k) {
  const out = [];
  for (const b of [1, -1]) for (let a = 0; 3 * a * a <= k + 1; a++) if (b * (3 * a * a - k * b * b) === 1) out.push([Math.abs(a * (a * a - 3 * k)), a * a + k]);
  return out.sort((p, q) => p[1] - q[1]);
}
export function search(k) {
  const out = [];
  for (let y = 1; y <= LIMIT; y++) {
    const s = y ** 3 - k, x = Math.round(Math.sqrt(Math.max(s, 0)));
    if (x * x === s) out.push([x, y]);
  }
  return out;
}
export const state = (k) => { const s = search(k), a = argument(k); return !s.length ? "none" : s.length === a.length ? "same" : "less"; };
const pairs = (l, k) => (l.length ? `$${l.map(([x, y]) => `${x}^2 + ${k} = ${y}^3`).join("$, $")}$` : "nothing");
export const cubesSay = (k) => `The argument finds ${pairs(argument(k), k)}. The search finds ${pairs(search(k), k)}.`;

/** n^2 + n + q. */
export const euler = (n, q) => n * n + n + q;
export const rowSay = (q) => {
  const v = Array.from({ length: q - 1 }, (_, n) => euler(n, q)), n = v.findIndex((a) => !prime(a));
  return n < 0 ? `$q = ${q}$: ${q === 2 ? "the framed number is a prime" : `all $${q - 1}$ framed numbers are primes`}.` : `$q = ${q}$: for $n = ${n}$ the number is $${v[n]} = ${primes(v[n]).join(" \\cdot ")}$, not a prime.`;
};

/** Messages of dots and dashes, and lists of words. */
export const MORSE = { A: "01", B: "1000", C: "1010", D: "100", E: "0", F: "0010", G: "110", H: "0000", I: "00", J: "0111", K: "101", L: "0100", M: "11", N: "10", O: "111", P: "0110", Q: "1101", R: "010", S: "000", T: "1", U: "001", V: "0001", W: "011", X: "1001", Y: "1011", Z: "1100" };
export const CODES = [["0", "01", "10"], ["0", "01", "11"], ["00", "01", "10", "11"], ["01", "10", "011", "110"]];
export const readings = (s, words) => (s === "" ? [[]] : words.filter((w) => s.startsWith(w)).flatMap((w) => readings(s.slice(w.length), words).map((r) => [w, ...r])));
export const wordsSay = (s, words) => {
  const k = readings(s, words).length;
  return s === "" ? "The message is empty." : k === 0 ? `$${s}$ cannot be split into words of the list.` : `$${s}$ can be split in $${k}$ ${k === 1 ? "way" : "ways"}.`;
};
