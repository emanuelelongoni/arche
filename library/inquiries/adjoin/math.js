// The mathematics of the pieces, without a page.
export const many = (n, one, more = `${one}s`) => `${n} ${n === 1 ? one : more}`;
const gcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
export const frac = (n, d = 1n) => { const g = gcd(n, d) || 1n; return d < 0n ? [-n / g, -d / g] : [n / g, d / g]; };
const add = ([a, b], [c, d]) => frac(a * d + c * b, b * d), mul = ([a, b], [c, d]) => frac(a * c, b * d);
export const zero = [[0n, 1n], [0n, 1n]];
/** The four keys on a number p + q√2. */
export const keys = {
  plus: ([p, q]) => [add(p, [1n, 1n]), q],
  minus: ([p, q]) => [add(p, [-1n, 1n]), q],
  root: ([p, q]) => [mul(q, [2n, 1n]), p],
  turn: ([p, q]) => {
    const n = add(mul(p, p), mul([-2n, 1n], mul(q, q)));
    if (!n[0]) return null;
    const i = frac(n[1], n[0]);
    return [mul(p, i), mul(mul(q, [-1n, 1n]), i)];
  },
};
/** p + q√2 as a decimal. If the two parts nearly cancel, calculate with (p² − 2q²)/(p − q√2). */
export const value = ([p, q]) => {
  const f = ([a, b]) => Number(a) / Number(b), a = f(p), b = f(q) * Math.SQRT2;
  if (a * b >= 0) return a + b;
  return f(add(mul(p, p), mul([-2n, 1n], mul(q, q)))) / (a - b);
};
const isqrt = (n) => { if (n < 2n) return n; let x = 1n << BigInt((n.toString(2).length + 1) >> 1); for (;;) { const y = (x + n / x) >> 1n; if (y >= x) return x; x = y; } };
const floor = (a, b) => (a < 0n && a % b ? a / b - 1n : a / b);
/** p + q√2, rounded to n decimals without an error: the floor of (2S(P + Q√2) + D) / 2D with S = 10^n, p = P/D and q = Q/D, in whole numbers. */
export const digits = ([p, q], n = 8) => {
  const D = p[1] * q[1], S = 10n ** BigInt(n), A = 2n * S * p[0] * q[1] + D, r = isqrt(8n * (S * q[0] * p[1]) ** 2n);
  const x = floor(q[0] < 0n ? A - r - 1n : A + r, 2n * D), s = `${x < 0n ? -x : x}`.padStart(n + 1, "0");
  return `${x < 0n ? "−" : ""}${s.slice(0, -n)}.${s.slice(-n)}`;
};
const FINE = 160n, R2 = isqrt(2n * 10n ** (2n * FINE)), R3 = isqrt(3n * 10n ** (2n * FINE));
/** The distance of p + q√2 from √3, in units of 10^-160. The parts have at most 9 digits. So the distance differs from each multiple of 10^-8 / 2 by more than 10^-137. It is enough to see
    this for the nearest multiple. |p| + |q|√2 is below 2.5 · 10^9, so this multiple is below 3 · 10^9 in size. The difference and its conjugates multiply to a rational number other than 0 with a denominator below 10^106,
    and all of them are below 10^10 in size. The error here is below 10^-150, so the rounding and the comparison with 10^-8 are right. */
export const gap = ([p, q]) => { const d = (p[0] * q[1] * 10n ** FINE + q[0] * p[1] * R2) / (p[1] * q[1]) - R3; return d < 0n ? -d : d; };
/** Such a distance in words, rounded to 8 decimals. */
export const gapWords = (d) => { const u = 10n ** (FINE - 8n), s = `${(d + u / 2n) / u}`.padStart(9, "0"); return d < u ? "less than 0.00000001" : `about ${s.slice(0, -8)}.${s.slice(-8)}`; };
const say = ([a, b]) => { const s = `${a < 0n ? -a : a}`; return b === 1n ? s : `\\frac{${s}}{${b}}`; };
export const exact = ([p, q]) => {
  if (!q[0]) return `${p[0] < 0n ? "-" : ""}${say(p)}`;
  const r = q[1] === 1n && (q[0] === 1n || q[0] === -1n) ? "" : say(q), root = `${r}\\sqrt2`;
  return p[0] ? `${p[0] < 0n ? "-" : ""}${say(p)} ${q[0] < 0n ? "-" : "+"} ${root}` : `${q[0] < 0n ? "-" : ""}${root}`;
};
const Q = (a, b = 1) => frac(BigInt(a), BigInt(b));
export const targets = [
  { name: "\\sqrt2 - 1", at: [Q(-1), Q(1)] },
  { name: "1 + \\frac1{\\sqrt2}", at: [Q(1), Q(1, 2)] },
  { name: "\\frac1{1 + 2\\sqrt2}", at: [Q(-1, 7), Q(2, 7)] },
  { name: "\\sqrt3", at: null, near: Math.sqrt(3) },
];
export const same = (x, y) => [0, 1].every((i) => x[i][0] === y[i][0] && x[i][1] === y[i][1]);

/** Worlds of numbers a + bt modulo p, with t² = c + dt. */
export const worlds = [
  { p: 2, c: 1, d: 1, name: "Modulo $2$, $t^2 = t + 1$" },
  { p: 2, c: 1, d: 0, name: "Modulo $2$, $t^2 = 1$" },
  { p: 3, c: 2, d: 0, name: "Modulo $3$, $t^2 = -1$" },
  { p: 3, c: 1, d: 0, name: "Modulo $3$, $t^2 = 1$" },
];
export const members = ({ p }) => Array.from({ length: p * p }, (_, i) => [i % p, Math.floor(i / p)]);
export const times = ({ p, c, d }, [a, b], [x, y]) => [(a * x + b * y * c) % p, (a * y + b * x + b * y * d) % p];
export const word = ([a, b]) => (b ? `${b > 1 ? b : ""}t${a ? ` + ${a}` : ""}` : `${a}`);
export const partner = (w, x) => members(w).find((y) => times(w, x, y).join() === "1,0");
export const timesWords = (w, x, y) => {
  const r = times(w, x, y), one = r.join() === "1,0", nil = r.join() === "0,0", trivial = [x, y].some((z) => z.join() === "0,0");
  return `$${/\+/.test(word(x)) ? `(${word(x)})` : word(x)} \\cdot ${/\+/.test(word(y)) ? `(${word(y)})` : word(y)} = ${word(r)}$. ${one ? (x.join() === y.join() ? "This number is its own partner." : "They are partners.") : nil && !trivial ? (x.join() === y.join() ? "This number is not 0, and its square is 0." : "Two numbers other than 0, and the product is 0.") : trivial ? "0 has no partner anywhere." : "Not yet a pair of partners."}`;
};

/** The square of the plan: r + q/r = p, q = a/b. */
export const plan = (p, [a, b], other = false) => {
  const D = p * p - (4 * a) / b;
  if (D < 0) return null;
  const r = (p + (other ? -1 : 1) * Math.sqrt(D)) / 2;
  return { r, s: p - r, count: a > 0 ? p * (1 + a * b) : 0 };
};
export const planWords = (p, [a, b], other) => {
  const t = plan(p, [a, b], other), dec = (x) => (Number.isInteger(x) ? `${x}` : `about ${x.toFixed(4)}`);
  if (!t) return "This equation has no real roots. So there is no shape with this ratio.";
  if (a < 0) return (t.r < 0 ? `This root is negative: ${dec(t.r)}. No rectangle has such a side.` : `One root is ${dec(t.r)}, and the other one is negative: ${dec(t.s)}. The strip would have to be filled up with a rectangle of negative width.`).replace(/-(?=\d)/g, "−");
  if (Math.abs(t.r - t.s) < 1e-9) return `Both roots are ${dec(t.r)}. The square consists of ${many(t.count, "rectangle")}.`;
  return `The ratio is 1 : r, and r is ${dec(t.r)}. The square consists of ${many(t.count, "rectangle")}. With the other root, ${dec(t.s)}, the same plan works.`;
};
/** All rectangles in units in which the square has the side p. */
export function tiles(p, [a, b], other) {
  const { r } = plan(p, [a, b], other), out = [];
  for (let k = 0; k < p; k++) {
    out.push([0, k, r, 1]);
    for (let i = 0; i < a; i++) for (let j = 0; j < b; j++) out.push([r + i / (b * r), k + j / b, 1 / (b * r), 1 / b]);
  }
  return out;
}

/** Complex numbers as pairs. */
export const C = { mul: ([a, b], [c, d]) => [a * c - b * d, a * d + b * c], add: ([a, b], [c, d]) => [a + c, b + d], size: ([a, b]) => Math.hypot(a, b) };
const pow = (z, n) => (n ? C.mul(z, pow(z, n - 1)) : [1, 0]), scale = (k, [a, b]) => [k * a, k * b], polar = (r, t) => [r * Math.cos(t), r * Math.sin(t)];
const fan = (n, r, t0 = 0) => Array.from({ length: n }, (_, k) => polar(r, t0 + (2 * Math.PI * k) / n));
/** Pairs of polynomials: the roots, and for each colour an equation P(a, b) = 0. */
export const tables = [
  { name: "$x^6 + 108$ and $x^3 - 2$", f: "x^6 + 108", g: "x^3 - 2", a: fan(6, 108 ** (1 / 6), Math.PI / 6), b: fan(3, 2 ** (1 / 3)),
    laws: [["18b = a^4", (a, b) => C.add(scale(18, b), scale(-1, pow(a, 4)))], ["36b = -a^4 - 18a", (a, b) => C.add(scale(36, b), C.add(pow(a, 4), scale(18, a)))], ["36b = -a^4 + 18a", (a, b) => C.add(scale(36, b), C.add(pow(a, 4), scale(-18, a)))]] },
  { name: "$x^2 - 2$ and $x^2 - 3$", f: "x^2 - 2", g: "x^2 - 3", a: fan(2, Math.SQRT2), b: fan(2, Math.sqrt(3)), laws: [["", () => [0, 0]]] },
  { name: "$x^4 - 2$ and $x^2 - 2$", f: "x^4 - 2", g: "x^2 - 2", a: fan(4, 2 ** 0.25), b: fan(2, Math.SQRT2),
    laws: [["b = a^2", (a, b) => C.add(b, scale(-1, pow(a, 2)))], ["b = -a^2", (a, b) => C.add(b, pow(a, 2))]] },
  { name: "$x^3 - 2$, twice", f: "x^3 - 2", g: "x^3 - 2", a: fan(3, 2 ** (1 / 3)), b: fan(3, 2 ** (1 / 3)),
    laws: [["b = a", (a, b) => C.add(b, scale(-1, a))], ["a^2 + ab + b^2 = 0", (a, b) => C.add(pow(a, 2), C.add(C.mul(a, b), pow(b, 2)))]] },
];
export const colour = (t, i, j) => t.laws.findIndex(([, P]) => C.size(P(t.a[i], t.b[j])) < 1e-6);
export const tableWords = (t, i, j) => {
  const k = colour(t, i, j), row = t.b.filter((_, y) => colour(t, i, y) === k).length, col = t.a.filter((_, x) => colour(t, x, j) === k).length;
  return `${t.laws[k][0] ? `Here $${t.laws[k][0]}$.` : "Every rational equation between $a$ and $b$ already follows from those of $a$ alone and of $b$ alone."} This colour has ${many(row, "cell")} in each row and ${many(col, "cell")} in each column.`;
};

/** Equations with their roots and the permutations of the roots that keep all rational equations, from generators. */
const cos = (n, ks) => ks.map((k) => [2 * Math.cos((2 * Math.PI * k) / n), 0]), c3 = 2 ** (1 / 3), w = Math.sqrt(3) / 2;
export const bills = [
  { name: "$x^5 - 2$", roots: fan(5, 2 ** 0.2), gens: [[1, 2, 3, 4, 0], [0, 2, 4, 1, 3]], view: 1.5 },
  { name: "$x^4 - 2$", roots: fan(4, 2 ** 0.25), gens: [[1, 2, 3, 0], [0, 3, 2, 1]], view: 1.5 },
  { name: "eleven parts", roots: cos(11, [1, 2, 4, 3, 5]), gens: [[1, 2, 3, 4, 0]], view: 2.2 },
  { name: "$x^3 - 2$", roots: fan(3, c3), gens: [[1, 2, 0], [0, 2, 1]], view: 1.6 },
  { name: "$x^5 - x - 1$", roots: null, poly: [-1, -1, 0, 0, 0, 1], gens: [[1, 2, 3, 4, 0], [1, 0, 2, 3, 4]], view: 1.5 },
  { name: "$(x^2 - 3)(x^3 - 2)(x^2 + x + 1)$", roots: [[Math.sqrt(3), 0], [-Math.sqrt(3), 0], ...fan(3, c3), [-0.5, w], [-0.5, -w]], gens: [[1, 0, 2, 3, 4, 5, 6], [0, 1, 3, 4, 2, 5, 6], [0, 1, 2, 4, 3, 6, 5]], view: 1.65 },
];
/** Where a root is drawn, at K units for 1, with one decimal as in the picture. */
export const place = ([x, y], K) => [x * K, -y * K].map((v) => Number(v.toFixed(1)));
/** How large the marks at these places may be, so that no two places to press overlap, nor two circles with their widest edge (3 beyond the circle): [place to press, circle]. */
export const marks = (places) => {
  const half = Math.min(...places.flatMap(([x, y], i) => places.slice(0, i).map(([a, b]) => Math.hypot(x - a, y - b) / 2)));
  return [Math.min(24, half), Math.min(15, half - 3)];
};
export function group(gens) {
  const n = gens[0].length, id = Array.from({ length: n }, (_, i) => i), seen = new Map([[id.join(), id]]), todo = [id];
  while (todo.length) { const s = todo.pop(); for (const g of gens) { const t = s.map((i) => g[i]); if (!seen.has(t.join())) seen.set(t.join(), t), todo.push(t); } }
  return [...seen.values()];
}
export const keeping = (G, bought) => G.filter((s) => bought.every((i) => s[i] === i));
export const price = (G, bought, i) => new Set(keeping(G, bought).map((s) => s[i])).size;
export const owned = (G, bought) => { const H = keeping(G, bought); return G[0].map((_, i) => i).filter((i) => H.every((s) => s[i] === i)); };

/** All complex roots of a polynomial, constant term first, by the method of Durand and Kerner. */
export function solve(f) {
  const n = f.length - 1, lead = f[n], R = 1 + Math.max(...f.slice(0, n).map((x) => Math.abs(x / lead)));
  let z = Array.from({ length: n }, (_, k) => polar(R * 0.7, 0.4 + (2 * Math.PI * k) / n));
  const at = (x) => f.reduceRight((s, c) => C.add(C.mul(s, x), [c / lead, 0]), [0, 0]);
  const over = ([a, b], [c, d]) => { const m = c * c + d * d; return [(a * c + b * d) / m, (b * c - a * d) / m]; };
  for (let t = 0; t < 400; t++) {
    let move = 0;
    z = z.map((x, i) => {
      const d = z.reduce((s, y, j) => (j === i ? s : C.mul(s, C.add(x, scale(-1, y)))), [1, 0]);
      if (C.size(d) < 1e-300) return [x[0] + 1e-6, x[1]];
      const e = over(at(x), d);
      move = Math.max(move, C.size(e));
      return C.add(x, scale(-1, e));
    });
    if (move < 1e-14) break;
  }
  return z;
}
bills[4].roots = solve(bills[4].poly).sort((a, b) => a[0] - b[0] || a[1] - b[1]);

export const pairs = (n) => (n * (n - 1n)) / 2n;
export const twos = (n) => { let k = 0; while (n % 2n === 0n) (n /= 2n), k++; return k; };

/** Is the polynomial, constant term first, divisible by a rational one of smaller degree? Try sets of roots. */
export function factorOf(f, z, i) {
  const n = z.length, lead = f[n], sets = [[i]];
  for (let size = 1; size < n; size++) {
    const next = [];
    for (const s of sets.splice(0)) {
      const g = s.reduce((p, k) => { const out = Array(p.length + 1).fill([0, 0]); p.forEach((c, m) => { out[m + 1] = C.add(out[m + 1], c); out[m] = C.add(out[m], C.mul(c, scale(-1, z[k]))); }); return out; }, [[1, 0]]);
      if (g.every(([a, b]) => Math.abs(b) < 1e-7 && Math.abs(a * lead - Math.round(a * lead)) < 1e-6)) return whole(g.map(([a]) => Math.round(a * lead)));
      for (let k = 0; k < n; k++) if (k !== i && !s.slice(1).some((m) => m >= k)) next.push([...s, k]);
    }
    sets.push(...next);
  }
  return f;
}
const whole = (g) => { const d = g.reduce((a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; }, 0), s = g.at(-1) < 0 ? -1 : 1; return g.map((x) => (s * x) / d + 0); };
/** All polynomials with positive leading coefficient whose degree and coefficients (without signs) add up to `size`. */
export function ofSize(size) {
  const out = [];
  const go = (list, left, n) => {
    if (list.length === n) return left > 0 && out.push([...list, left]);
    for (let c = -left + 1; c < left; c++) go([...list, c], left - Math.abs(c), n);
  };
  for (let n = 1; n < size; n++) go([], size - n, n);
  return out;
}
/** The list up to a size: each number once, with its irreducible polynomial and the size at which it first appears. */
export function list(size) {
  const all = [], seen = new Map(), key = ([a, b]) => `${Math.round(a * 1e6) + 0} ${Math.round(b * 1e6) + 0}`;
  for (let s = 2; s <= size; s++) for (const f of ofSize(s)) {
    if (!f[0] && f.length > 2) continue; // a factor x: the other roots came earlier
    const g = f.reduce((a, b) => { b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; }, 0);
    if (g > 1) continue;
    const z = solve(f);
    if (repeated(z)) continue;
    z.forEach((x, i) => {
      if (seen.has(key(x))) return;
      const at = x.map((v) => (Math.abs(v) < 1e-9 ? 0 : v));
      seen.set(key(x), 1);
      all.push({ at, size: s, f: factorOf(f, z, i) });
    });
  }
  return all;
}
const repeated = (z) => z.some((x, i) => z.some((y, j) => j < i && Math.hypot(x[0] - y[0], x[1] - y[1]) < 1e-4));
export const show = (f) => f.map((c, k) => [c, k]).reverse().filter(([c]) => c).map(([c, k], i) => `${c < 0 ? (i ? " - " : "-") : i ? " + " : ""}${Math.abs(c) === 1 && k ? "" : Math.abs(c)}${k ? (k === 1 ? "x" : `x^${k}`) : ""}`).join("");
export const short = ([a, b]) => { const f = (x) => (Math.abs(x * 1e4 - Math.round(x * 1e4)) < 1e-5 && Math.abs(x - Math.round(x)) > 1e-7 ? `${Math.abs(Math.round(x * 1e4) / 1e4)}` : Math.abs(x - Math.round(x)) < 1e-7 ? `${Math.abs(Math.round(x))}` : `${(Math.floor(Math.abs(x) * 1e4) / 1e4).toFixed(4)}\\dots`); return b === 0 ? `${a < 0 ? "-" : ""}${f(a)}` : `${Math.abs(a) < 1e-9 ? "" : `${a < 0 ? "-" : ""}${f(a)} `}${b < 0 ? "-" : Math.abs(a) < 1e-9 ? "" : "+"} ${Math.abs(Math.abs(b) - 1) < 1e-9 ? "" : `${f(b)}\\,`}i`; };
