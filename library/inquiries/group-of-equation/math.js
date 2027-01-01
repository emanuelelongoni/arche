// The mathematics behind the pieces of "The closed box". No page is needed here, so check.mjs can test everything.
const range = (n) => Array.from({ length: n }, (_, i) => i);
export const many = (n, word) => `${n} ${word}${n === 1 ? "" : "s"}`;

// ---- shuffles: p[i] is the place to which the cup at the place i goes
export const perms = (n) => (n ? perms(n - 1).flatMap((p) => range(n).map((k) => [...p.slice(0, k), n - 1, ...p.slice(k)])).sort((a, b) => (a.join() < b.join() ? -1 : 1)) : [[]]);
/** First b, then a. */
export const after = (a, b) => b.map((i) => a[i]);
export const inverse = (p) => p.reduce((q, x, i) => ((q[x] = i), q), []);
export function rounds(p) {
  const seen = new Set(), out = [];
  for (const i of range(p.length)) if (!seen.has(i)) { const c = []; for (let k = i; !seen.has(k); k = p[k]) seen.add(k), c.push(k); out.push(c); }
  return out;
}
export const pattern = (p) => rounds(p).map((c) => c.length).sort((a, b) => a - b);
export const even = (p) => (p.length - rounds(p).length) % 2 === 0;
export function closure(gens, n) {
  const id = range(n), all = new Map([[id.join(), id]]);
  for (const p of all.values()) for (const g of gens) { const q = after(g, p); if (!all.has(q.join())) all.set(q.join(), q); }
  return [...all.values()];
}

// ---- the box with four cups
const four = [[1, 2, 3, 0]], swap = [2, 1, 0, 3], turn3 = [1, 2, 0, 3], doubles = [[1, 0, 3, 2], [2, 3, 0, 1]];
export const boxes = [[turn3, [1, 0, 2, 3]], [...doubles, turn3], [...four, swap], four, [...four, [1, 0, 2, 3]], doubles, [turn3]].map((g) => closure(g, 4));
export const press = (G, chance) => G[Math.min(G.length - 1, Math.floor(chance * G.length))];
export const saysPress = (seen, total, p) => {
  const moved = p.filter((x, i) => x !== i).length;
  return `Press ${total}: ${moved ? `${many(moved, "cup")} moved` : "nothing moved"}. So far you have seen ${many(seen.size, "different shuffle")}.`;
};
export const saysOpen = (seen, G) => {
  const all = seen.size === G.length, rest = closure([...seen.values()], 4).length;
  return `The list has ${many(G.length, "entry").replace("entrys", "entries")}. ${all ? "You have seen all of them." : `You have seen ${seen.size}. ${rest === G.length ? "The others follow from these." : rest === 1 ? "Nothing else follows from this." : `From these only ${rest} follow.`}`}`;
};

// ---- drawings on four places: a set of arrows "ij"
const S4 = perms(4);
export const kept = (arrows) => S4.filter((p) => arrows.every(([i, j]) => arrows.some(([k, l]) => k === p[i] && l === p[j])));
export const saysDrawing = (arrows) => `This drawing is kept by $${kept(arrows).length}$ of the $24$ shuffles.`;

// ---- the two parabolas: x^4 + bx^2 + cx + d, and the curves y^2 + by + cx + d + t(x^2 - y) = 0
export const quartics = [{ b: -8, c: 4, d: 7, name: "x^4 - 8x^2 + 4x + 7" }, { b: -7, c: 2, d: 1, name: "x^4 - 7x^2 + 2x + 1" }];
export function realRoots(f, low = -20, high = 20) {
  // coefficients from the leading one; simple real roots by a search for changes of sign
  const at = (x) => f.reduce((s, c) => s * x + c, 0), out = [], step = 1 / 256;
  for (let x = low; x < high; x += step) if (at(x) * at(x + step) < 0) { let [l, h] = [x, x + step]; for (let i = 0; i < 60; i++) { const m = (l + h) / 2; at(l) * at(m) <= 0 ? (h = m) : (l = m); } out.push((l + h) / 2); } else if (at(x) === 0) out.push(x);
  return out;
}
export const rootsOf = (q) => realRoots([1, 0, q.b, q.c, q.d], -5, 5);
export const splitValues = (q) => realRoots([1, -2 * q.b, q.b ** 2 - 4 * q.d, q.c ** 2]);
export const curve = (q, t) => (x, y) => y * y + q.b * y + q.c * x + q.d + t * (x * x - y);
/** The splitting value that the slider means, if it is near enough. */
export const caught = (q, t) => splitValues(q).find((s) => Math.abs(s - t) < 0.06);
/** Which roots lie on one line for a splitting value: t = -(a + b)^2. */
export function pairing(q, s) {
  const r = rootsOf(q), k = [1, 2, 3].reduce((m, j) => (Math.abs((r[0] + r[j]) ** 2 + s) < Math.abs((r[0] + r[m]) ** 2 + s) ? j : m), 1);
  return [[0, k], [1, 2, 3].filter((j) => j !== k)];
}
export const lineThrough = (a, b) => [a + b, -a * b];
/** Pieces of the curve in the window, by squares of a grid. */
export function contour(F, [x0, x1], [y0, y1], n = 110) {
  const out = [], X = (i) => x0 + ((x1 - x0) * i) / n, Y = (j) => y0 + ((y1 - y0) * j) / n, v = range(n + 1).map((i) => range(n + 1).map((j) => F(X(i), Y(j)) || 1e-12));
  for (const i of range(n)) for (const j of range(n)) {
    const c = [[i, j], [i + 1, j], [i + 1, j + 1], [i, j + 1]], cut = [];
    c.forEach(([a, b], k) => { const [e, f] = c[(k + 1) % 4], u = v[a][b], w = v[e][f]; if (u * w < 0) { const s = u / (u - w); cut.push([X(a) + s * (X(e) - X(a)), Y(b) + s * (Y(f) - Y(b))]); } });
    for (let k = 0; k + 1 < cut.length; k += 2) out.push([cut[k], cut[k + 1]]);
  }
  return out;
}
export const tidy = (x) => (Math.abs(x - Math.round(x)) < 1e-9 ? `${Math.round(x)}` : x.toFixed(3));
/** The value of t that is drawn: the splitting value, if the slider means one. */
export const saysValue = (q, t) => { const s = caught(q, t), v = t.toFixed(1); return s === undefined || Math.abs(s - +v) < 1e-9 ? `$t = ${v}$` : `$t \\approx ${tidy(s)}$ (the slider stands at $${v}$)`; };
export const saysCurve = (q, t) => { const s = caught(q, t); return s === undefined ? "One curve through the four points." : `Two lines! Here $t ${Number.isInteger(+tidy(s)) ? "=" : "\\approx"} ${tidy(s)}$.`; };

// ---- one number that knows them all
export const known = [
  { name: "x^3 - 3x + 1", f: [1, 0, -3, 1], c: [1, -1, 0], box: closure([[1, 2, 0]], 3) },
  { name: "x^3 - 4x + 1", f: [1, 0, -4, 1], c: [1, -1, 0], box: perms(3) },
  { name: "x^4 - 8x^2 + 4x + 7", f: [1, 0, -8, 4, 7], c: [0, 1, 2, 4], box: closure([[1, 2, 3, 0], [0, 3, 2, 1]], 4) },
];
/** All V_pi with their pi and the number of their factor. The first one is that of the numbering for which the formulas are made. */
export function table(e) {
  const r = realRoots(e.f, -5, 5), all = perms(r.length), V = (p) => e.c.reduce((s, c, i) => s + c * r[p[i]], 0), first = range(r.length);
  // V_pi and V_rho belong to one factor if rho = sigma pi with sigma in the box
  const classes = [];
  const list = all.map((p) => { const key = e.box.map((s) => after(s, p).join()).sort()[0]; if (!classes.includes(key)) classes.push(key); return { p, V: V(p), key }; });
  const start = first.join(), order = [list.find((v) => v.p.join() === start).key, ...classes.filter((k) => k !== list.find((v) => v.p.join() === start).key)];
  return { roots: r, list: list.map(({ p, V, key }) => ({ p, V, factor: order.indexOf(key) })).sort((a, b) => a.V - b.V) };
}
/** The formulas A_i, made for the first factor, at the number v. */
export function formulas(e, T, v) {
  const nodes = T.list.filter((w) => w.factor === 0);
  return range(T.roots.length).map((i) => nodes.reduce((s, a) => s + T.roots[a.p[i]] * nodes.reduce((m, b) => (a === b ? m : (m * (v - b.V)) / (a.V - b.V)), 1), 0));
}
export const short = (x) => { const a = Math.abs(x); return (a < 1e4 ? x.toFixed(3) : `${x < 0 ? "-" : ""}${Math.round(a)}`).replace("-", "−"); };
export function saysRow(e, T, k) {
  const { p, factor } = T.list[k], n = p.length;
  return factor ? "These are not the roots. This number belongs to another factor of $F$." : `All ${n === 3 ? "three" : "four"} roots come out, in the order $${p.map((i) => `\\alpha_${i + 1}`).join("\\;")}$.`;
}

// ---- polynomials modulo p, coefficients from the constant one
const trim = (f) => { while (f.length && !f.at(-1)) f.pop(); return f; };
const mod = (x, p) => ((x % p) + p) % p;
const inv = (a, p) => { let r = 1; for (let e = p - 2, b = mod(a, p); e; e >>= 1, b = (b * b) % p) if (e & 1) r = (r * b) % p; return r; };
function divide(f, g, p) {
  const r = [...f], q = [], u = inv(g.at(-1), p);
  for (let k = r.length - g.length; k >= 0; k--) { const c = (r[k + g.length - 1] * u) % p; q[k] = c; if (c) g.forEach((x, i) => (r[k + i] = mod(r[k + i] - c * x, p))); }
  return [q, trim(r)];
}
const gcd = (f, g, p) => (g.length ? gcd(g, divide(f, g, p)[1], p) : f);
const times = (f, g, m, p) => { const r = Array(Math.max(0, f.length + g.length - 1)).fill(0); f.forEach((a, i) => g.forEach((b, j) => (r[i + j] = (r[i + j] + a * b) % p))); return divide(trim(r), m, p)[1]; };
/** The degrees of the irreducible factors modulo p, or undefined if there is a multiple root. */
export function degrees(f, p) {
  let g = trim([...f].reverse().map((c) => mod(c, p)));
  if (gcd(g, trim(g.map((c, i) => (c * i) % p).slice(1)), p).length !== 1) return undefined;
  const out = [];
  let x = divide([0, 1], g, p)[1];
  for (let d = 1; g.length > 1; d++) {
    let y = [1];
    for (let e = p, b = x; e; e >>= 1) { if (e & 1) y = times(y, b, g, p); b = times(b, b, g, p); }
    x = y;
    const h = [...x]; while (h.length < 2) h.push(0); h[1] = mod(h[1] - 1, p);
    const t = gcd(g, trim(h), p);
    for (let k = 0; k < (t.length - 1) / d; k++) out.push(d);
    g = divide(g, t, p)[0];
    if (g.length > 1) x = divide(x, g, p)[1];
  }
  return out.sort((a, b) => a - b);
}
export const primes = range(4000).slice(2).filter((n) => { for (let k = 2; k * k <= n; k++) if (n % k === 0) return false; return true; });
export const clocks = [
  { name: "x^5 - 4x + 2", f: [1, 0, 0, 0, -4, 2] },
  { name: "x^4 - 8x^2 + 4x + 7", f: [1, 0, -8, 4, 7] },
  { name: "x^3 - 3x + 1", f: [1, 0, -3, 1] },
  { name: "x^5 + 11x + 44", f: [1, 0, 0, 0, 11, 44] },
];
export const nextPrime = (f, p) => primes.find((q) => q > p && degrees(f, q));
/** What the display says. If the last press of n primes found only k of them, the list is at its end. */
export const saysClock = (p, d, k, n) => (p ? `Clock with ${p} hours: ${d.length === 1 ? `one factor, of degree ${d[0]}` : `${d.length} factors, of degrees ${d.join(", ")}`}.${k < n ? ` Only ${many(k, "prime")} could be added. The list here ends at 4000.` : ""}` : "Not yet pressed.");

// ---- six double stars on five places
const line = (a, b) => (a < b ? `${a}${b}` : `${b}${a}`);
const way = (c) => range(5).map((i) => line(c[i], c[(i + 1) % 5])).sort().join(" ");
/** Each double star as its closed way c and the star c0 c2 c4 c1 c3; the key does not say which is which. */
const keyOf = (c) => [way(c), way([0, 2, 4, 1, 3].map((i) => c[i]))].sort().join(" | ");
export const stars = (() => { const out = new Map(); for (const p of perms(4)) { const c = [0, ...p.map((x) => x + 1)], k = keyOf(c); if (!out.has(k)) out.set(k, c); } return [...out].map(([key, c]) => ({ key, c })); })();
export const starTo = (k, p) => { const key = keyOf(stars[k].c.map((i) => p[i])); return stars.findIndex((s) => s.key === key); };
export const saysStars = (p) => {
  if (p.every((x, i) => x === i)) return "Every place is where it was at the beginning. All six double stars are kept.";
  const q = range(6).map((k) => starTo(k, p)), stay = q.filter((x, i) => x === i).length;
  return stay === 1 ? "One double star is kept." : stay ? `${stay} double stars are kept.` : "No double star is kept.";
};
export const theta = (c, r) => range(5).reduce((s, i) => s + r[c[i]] ** 2 * (r[c[(i + 1) % 5]] * r[c[(i + 4) % 5]] + r[c[(i + 2) % 5]] * r[c[(i + 3) % 5]]), 0);

// ---- all x^5 + ax + b
export const A = 60, B = 100;
export const delta2 = (a, b) => 256 * a ** 5 + 3125 * b ** 4;
export const isSquare = (n) => n >= 0 && Math.round(Math.sqrt(n)) ** 2 === n;
const divisors = (b) => range(b).map((i) => i + 1).filter((v) => b % v === 0).flatMap((v) => [v, -v]);
export const splits = (a, b) => divisors(b).some((v) => v ** 5 + a * v + b === 0 || range(41).some((i) => { const u = i - 20, w = b / v; return w === 2 * u * v - u ** 3 && u * w + v * (u * u - v) === a; }));
const starry = (() => {
  // a whole y that solves (y + 2a)^4 (y^2 + 16a^2) = 3125 b^4 (y + 3a), sorted by a and b
  const out = new Map();
  for (let a = -A; a <= A; a++) {
    if (!a) { for (let b = 1; b <= B; b++) out.set(`0 ${b}`, 0); continue; }
    for (let y = -1500; y <= 1500; y++) {
      const down = 3125 * (y + 3 * a), up = (y + 2 * a) ** 4 * (y * y + 16 * a * a), b = Math.round((up / down) ** 0.25);
      if (down * up > 0 && b >= 1 && b <= B && (BigInt(y) + 2n * BigInt(a)) ** 4n * BigInt(y * y + 16 * a * a) === 3125n * BigInt(b) ** 4n * BigInt(y + 3 * a)) out.set(`${a} ${b}`, y);
    }
  }
  return out;
})();
export const starValue = (a, b) => starry.get(`${a} ${b}`);
/** The number of shuffles in the box, or 0 if the polynomial is a product. Why 10 and not 5, and why the searches are long enough, is said in notes.md. */
export const size = (a, b) => (splits(a, b) ? 0 : starValue(a, b) !== undefined ? (isSquare(delta2(a, b)) ? 10 : 20) : isSquare(delta2(a, b)) ? 60 : 120);
export const rare = () => range(2 * A + 1).flatMap((i) => range(B).map((j) => [i - A, j + 1])).map(([a, b]) => [a, b, size(a, b)]).filter(([, , n]) => n !== 120);
export const saysBoxOf = (a, b) => {
  const n = size(a, b);
  if (!n) return "This polynomial is a product. Its roots are of several kinds.";
  return `The box has ${n} shuffles. ${starValue(a, b) === undefined ? "No double star is kept" : "A double star is kept"}, and ${isSquare(delta2(a, b)) ? "all shuffles are even" : "not all shuffles are even"}.`;
};
export const nameOf = (a, b) => `x^5 ${a ? `${a < 0 ? "-" : "+"} ${Math.abs(a) === 1 ? "" : Math.abs(a)}x ` : ""}+ ${b}`;
