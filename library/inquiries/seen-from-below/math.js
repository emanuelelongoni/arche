// The mathematics of "Only so much room", without drawing.
export const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
const minus = (x) => `${x}`.replace("-", "−");

// digits -------------------------------------------------------------------
export const isqrt = (n) => {
  if (n < 2n) return n;
  let x = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) { const y = (x + n / x) >> 1n; if (y >= x) return x; x = y; }
};
const P = 40, ONE = 10n ** BigInt(P);
const root = (n) => isqrt(BigInt(n) * ONE * ONE);
const cut = (v) => { const s = `${v}`.padStart(P + 1, "0"); return [s.slice(0, -P), s.slice(-P)]; };
export const SENTENCES = [
  ["$\\sqrt{10} + \\sqrt{51} + \\sqrt{65}$", "$\\sqrt{20} + \\sqrt{28} + \\sqrt{74}$", root(10) + root(51) + root(65), root(20) + root(28) + root(74)],
  ["$\\sqrt3 + \\sqrt7$", "$\\sqrt{10 + \\sqrt{84}}$", root(3) + root(7), isqrt((10n * ONE + root(84)) * ONE)],
];
/** How many digits after the point the two sides have in common, as far as n. */
export const common = (i, n) => {
  const [, a] = cut(SENTENCES[i][2]), [, b] = cut(SENTENCES[i][3]);
  let k = 0;
  while (k < n && a[k] === b[k]) k++;
  return k;
};
export const shown = (i, side, n) => { const [w, f] = cut(SENTENCES[i][2 + side]); return [`${w}.`, f.slice(0, n)]; };
export const digitsSay = (i, n) => {
  const k = common(i, n);
  return k === n ? `The first $${n}$ digits after the point are the same.` : `The digit number $${k + 1}$ after the point is different. So the two sides are not equal.`;
};

// three kinds of steps -------------------------------------------------------
export const total = ([x, y, z]) => x + y * Math.SQRT2 + z * Math.sqrt(5);
const near0 = (v) => (Math.abs(v) < 0.01 ? v.toFixed(6) : v.toFixed(3)).replace("-", "−");
export const cancelSays = (k, best) => {
  if (k.every((v) => !v)) return best ? `Nothing chosen. The nearest to $0$ so far was $${near0(total(best))}$.` : "Nothing chosen yet.";
  return `The sum is $${near0(total(k))}$. The nearest to $0$ so far: $${near0(total(best))}$, with $x = ${minus(best[0])}$, $y = ${minus(best[1])}$, $z = ${minus(best[2])}$.`;
};

// sums of roots as lists: Map from squarefree d to a whole number --------------
export const pull = (n) => { let m = 1, d = n; for (let k = 2; k * k <= d; k++) while (d % (k * k) === 0) (d /= k * k), (m *= k); return [m, d]; };
export const primes = (n) => { const out = []; for (let p = 2; n > 1; p++) if (n % p === 0) { out.push(p); while (n % p === 0) n /= p; } return out; };
export const times = (A, B) => {
  const out = new Map();
  for (const [d, a] of A) for (const [e, b] of B) { const g = gcd(d, e), f = (d / g) * (e / g); out.set(f, (out.get(f) ?? 0n) + a * b * BigInt(g)); }
  for (const [d, c] of out) if (!c) out.delete(d);
  return out;
};
export const list = (terms) => {
  const out = new Map();
  for (const [s, n] of terms) { const [m, d] = pull(n); out.set(d, (out.get(d) ?? 0n) + BigInt(s * m)); }
  for (const [d, c] of out) if (!c) out.delete(d);
  return out;
};
/** The patterns of signs that turns make on the roots of these numbers. */
export const patterns = (ns) => {
  const ps = [...new Set(ns.flatMap((n) => primes(pull(n)[1])))], seen = new Map();
  for (let t = 0; t < 1 << ps.length; t++) {
    const pat = ns.map((n) => (primes(pull(n)[1]).filter((p) => (t >> ps.indexOf(p)) & 1).length % 2 ? -1 : 1));
    seen.set(pat.join(), pat);
  }
  return [...seen.values()];
};
/** The product of a signed sum of roots with all its relatives: [how many, the whole number]. */
export const product = (terms) => {
  const all = patterns(terms.map((t) => t[1]));
  const p = all.reduce((acc, pat) => times(acc, list(terms.map(([s, n], i) => [s * pat[i], n]))), new Map([[1, 1n]]));
  if ([...p.keys()].some((d) => d !== 1)) throw new Error("not a whole number");
  return [all.length, p.get(1) ?? 0n];
};
const rt = (n) => `\\sqrt{${n}}`;
export const scalesSay = ([a, b, c, d]) => {
  const t = [[1, a], [1, b], [-1, c], [-1, d]], l = list(t), v = Math.sqrt(a) + Math.sqrt(b) - Math.sqrt(c) - Math.sqrt(d);
  if (!l.size) return `$${rt(a)} + ${rt(b)} = ${rt(c)} + ${rt(d)}$. Both sides are equal.`;
  const [n, p] = product(t), big = `${p}`.replace("-", "−");
  return `The ${v > 0 ? "left" : "right"} side is heavier, by $${Math.abs(v) < 0.001 ? Math.abs(v).toFixed(8) : Math.abs(v).toFixed(4)}$. ${n === 1 ? `This number has no other relatives, and is whole itself.` : `The difference and its relatives are $${n}$ numbers. Their product is $${big}$.`}`;
};

// roots under roots -----------------------------------------------------------
const whole = (n) => { const r = Math.round(Math.sqrt(n)); return r * r === n ? r : null; };
const half = (n) => (n % 2 ? `\\tfrac{${n}}2` : `${n / 2}`);
export const sides = (a, b) => (a * a < b ? null : [(a + Math.sqrt(a * a - b)) / 2, (a - Math.sqrt(a * a - b)) / 2]);
export const nestedSays = (a, b) => {
  const e = a * a - b, w = whole(e);
  if (e < 0) return `$a^2 - b = ${minus(e)}$ is negative. There is no such rectangle.`;
  const [x, y] = sides(a, b);
  if (w === null) return `$a^2 - b = ${e}$ is not a square. The sides $${x.toFixed(4)}\\ldots$ and $${y.toFixed(4)}\\ldots$ are not fractions.`;
  const sum = y ? `\\sqrt{${half(a + w)}} + \\sqrt{${half(a - w)}}` : `\\sqrt{${half(a + w)}}`;
  return `$a^2 - b = ${e} = ${w}^2$. The sides are $${half(a + w)}$ and $${half(a - w)}$, so $\\sqrt{${a} + \\sqrt{${b}}} = ${sum}$.`;
};

// back from a mixture -----------------------------------------------------------
/** a from b = ua + va², as [[c0, c1, c2], D] with a = (c0 + c1 b + c2 b²) / D. */
export const back = (u, v) => {
  const D = u ** 3 - 2 * v ** 3;
  if (!D) return null;
  let c = [4 * u * v * v, u * u, -v], g = [...c, D].reduce((x, y) => gcd(x, y), 0) * Math.sign(D);
  return [c.map((x) => x / g || 0), D / g];
};
const poly = (c, names) => {
  let out = "";
  c.forEach((k, i) => { if (k) out += `${out ? (k > 0 ? " + " : " - ") : k < 0 ? "-" : ""}${Math.abs(k) === 1 && names[i] ? "" : Math.abs(k)}${names[i]}`; });
  return out || "0";
};
export const recoverSays = (u, v) => {
  const s = back(u, v);
  if (!s) return "$b = 0$. This says nothing about $a$.";
  const [c, D] = s, up = poly([c[2], c[1], c[0]], ["b^2", "b", ""]);
  const many = c.filter(Boolean).length > 1;
  return `$b = ${poly([u, v], ["a", "a^2"])}$. The way back: $a = ${D === 1 ? up : many ? `\\tfrac1{${D}}(${up})` : `\\tfrac{${up}}{${D}}`}$.`;
};

// coins in a bag --------------------------------------------------------------------
export const TOP = 30;
/** The lightest possible heaviest coin, for 3, 4, 5 kinds and three coins in the bag (check.mjs searches). */
export const LIGHTEST = { 3: 5, 4: 12, 5: 24 };
/** All bags of h coins, as lists of weights. */
export const bags = (weights, h = 3) => {
  const w = [...weights].sort((a, b) => a - b), out = [];
  const go = (i, bag) => { if (bag.length === h) { out.push(bag); return; } for (let j = i; j < w.length; j++) go(j, [...bag, w[j]]); };
  go(0, []);
  return out;
};
/** For each total the bags that have it. */
export const totals = (weights, h = 3) => {
  const t = new Map();
  for (const b of bags(weights, h)) { const s = b.reduce((x, y) => x + y, 0); t.set(s, [...(t.get(s) ?? []), b]); }
  return t;
};
export const bagSay = (k, weights) => {
  if (weights.length < k) return `Choose ${["", "one more weight", "two more weights"][k - weights.length] ?? `$${k - weights.length}$ more weights`}.`;
  const t = totals(weights), all = bags(weights).length, top = Math.max(...weights);
  const clash = [...t.entries()].filter(([, b]) => b.length > 1).sort(([a], [b]) => a - b)[0];
  if (clash) return `$${all}$ bags, but only $${t.size}$ different totals. For example $${clash[1][0].join(" + ")} = ${clash[1][1].join(" + ")}$.`;
  return `All $${all}$ bags have different totals. The heaviest coin weighs $${top}$ grams. ${top === LIGHTEST[k] ? "No choice does better." : "It can be lighter."}`;
};
