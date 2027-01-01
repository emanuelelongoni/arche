// The mathematics of the pieces of "The pile that changes nothing", without a page.
const seq = (n) => Array.from({ length: n }, (_, i) => i);

// Sand on an n by n board, field by field in one list.
export const sides = (n, f) => {
  const i = Math.floor(f / n), j = f % n;
  return [[i - 1, j], [i + 1, j], [i, j - 1], [i, j + 1]].filter(([a, b]) => a >= 0 && b >= 0 && a < n && b < n).map(([a, b]) => a * n + b);
};
export const topple = (p, n, f) => { const q = [...p]; q[f] -= 4; for (const g of sides(n, f)) q[g]++; return q; };
export const ready = (p) => p.findIndex((v) => v > 3);
export const settle = (p, n, pick = ready) => {
  let steps = 0;
  for (let f; (f = pick(p)) >= 0; steps++) p = topple(p, n, f);
  return { p, steps };
};
export const plus = (p, q) => p.map((v, i) => v + q[i]);
export const sum = (p, q, n) => settle(plus(p, q), n).p;
export const grains = (p) => p.reduce((a, b) => a + b, 0);
export const same = (p, q) => p.every((v, i) => v === q[i]);
export const nothing = (n) => { const six = Array(n * n).fill(6), s = settle(six, n).p; return settle(six.map((v, i) => v - s[i]), n).p; };
export const sandSays = (p, q, n) => {
  const { p: r, steps } = settle(plus(p, q), n), lost = grains(p) + grains(q) - grains(r);
  const how = steps ? `${steps} ${steps === 1 ? "toppling" : "topplings"}, ${lost} ${lost === 1 ? "grain" : "grains"} fell off the board.` : "Nothing topples.";
  if (!grains(q)) return `${how} The second board is still empty.`;
  return `${how} ${same(r, p) ? "The sum is the first board again!" : "The sum is not the first board."}`;
};

// Powers of a on division by n.
export const powers = (a, n) => {
  const list = [a % n];
  for (;;) {
    const v = (list.at(-1) * a) % n, k = list.indexOf(v);
    if (k >= 0) return { list, tail: k, ring: list.length - k };
    list.push(v);
  }
};
export const still = (a, n) => { const w = powers(a, n); return w.list.slice(w.tail).find((v) => (v * v) % n === v); };
export const powersSay = (a, n) => {
  const { tail, ring } = powers(a, n), e = still(a, n);
  const before = tail ? `${tail} ${tail === 1 ? "number is" : "numbers are"} never seen again, then a ring of length $${ring}$ follows.` : `The path is a ring of length $${ring}$ from the start.`;
  return `${before} On it lies $${e}$, and $${e} \\cdot ${e}$ leaves the remainder $${e}$.`;
};

// Twelve numbers 0 to 11 in colours.
export const WAYS = [
  { name: "$+$ on the clock", sign: "+", of: (a, b) => (a + b) % 12 },
  { name: "the larger one", sign: "\\text{ with }", of: (a, b) => Math.max(a, b) },
  { name: "$\\cdot$ on the clock", sign: "\\cdot", of: (a, b) => (a * b) % 12 },
];
export const COLOURS = ["blue", "red", "yellow", "green"];
/** Two pairs with the same colours whose results have different ones, or null. */
export const clash = (col, of) => {
  const seen = new Map();
  for (let a = 0; a < 12; a++) for (let b = 0; b < 12; b++) {
    const k = `${col[a]} ${col[b]}`, c = col[of(a, b)], old = seen.get(k);
    if (!old) seen.set(k, [a, b, c]);
    else if (old[2] !== c) return [old.slice(0, 2), [a, b]];
  }
  return null;
};
export const forgetSays = (col, way) => {
  const bad = clash(col, way.of), many = new Set(col).size, C = (v) => COLOURS[col[v]];
  if (!bad) return many === 1 ? "One can calculate with the colours. But there is only one colour." : `One can calculate with the ${many} colours alone.`;
  const [[a, b], [x, y]] = bad, one = (p, q) => `$${p} ${way.sign} ${q}$ gives $${way.of(p, q)}$, which is ${C(way.of(p, q))}`;
  return `Not possible. ${C(a)[0].toUpperCase() + C(a).slice(1)} with ${C(b)} is not decided: ${one(a, b)}, and ${one(x, y)}.`;
};

// The two clocks of the board with four fields.
export const hours = ([a, b, c, d]) => [(a + 2 * b + 2 * c + 7 * d) % 24, (b + 7 * c + 4 * d) % 8];
export const clocksSay = (p) => {
  const [u, v] = hours(p), f = ready(p), all = grains(p);
  if (!all) return "The board is empty. Both hands are at the top.";
  if (f >= 0) return `A field has ${p[f]} grains and can topple.`;
  return u || v ? "The board is at rest." : "The board is at rest, and both hands are at the top!";
};

// Cubes: 27 places, place 9x + 3y + z for row x, column y and layer z.
export const shadows = (on) => [0, 1, 2].map((drop) => {
  const s = Array(9).fill(false);
  on.forEach((v, i) => { if (v) { const c = [Math.floor(i / 9), Math.floor(i / 3) % 3, i % 3].filter((_, k) => k !== drop); s[3 * c[0] + c[1]] = true; } });
  return s;
});
export const cubesSay = (on) => {
  const k = on.filter(Boolean).length, free = shadows(on).flat().filter((v) => !v).length;
  return `${k} ${k === 1 ? "cube" : "cubes"}. ${free ? `Light comes through at ${free} ${free === 1 ? "place" : "places"}.` : "No light comes through."}`;
};

// Networks: a list of bridges [i, j] with i < j; the smaller number goes to i.
export const run = (net, v) => net.reduce((w, [i, j]) => { const u = [...w]; u[i] = Math.min(w[i], w[j]); u[j] = Math.max(w[i], w[j]); return u; }, v);
export const rising = (v) => v.every((x, i) => !i || v[i - 1] <= x);
export const bits = (n) => seq(2 ** n).map((k) => seq(n).map((i) => (k >> (n - 1 - i)) & 1));
export const unsorted = (net, n) => bits(n).filter((v) => !rising(run(net, v)));
export const networkSays = (net, n) => {
  const bad = unsorted(net, n).length, all = 2 ** n, k = `${net.length} ${net.length === 1 ? "bridge" : "bridges"}.`;
  return bad ? `${k} ${all - bad} of ${all} inputs of zeros and ones come out sorted.` : `${k} All ${all} inputs of zeros and ones come out sorted.`;
};

// Rings: the pairs (x, y) with x on a ring of length m and y on one of length n.
export const walk = (x, y, m, n) => {
  const w = [];
  do { w.push([x, y]); x = (x + 1) % m; y = (y + 1) % n; } while (w[0][0] !== x || w[0][1] !== y);
  return w;
};
export const ringsSay = (found, m, n) => {
  const k = found.reduce((s, w) => s + w.length, 0), last = found.at(-1);
  const now = `The ring through $(${last[0].join(", ")})$ has length $${last.length}$.`;
  return k === m * n ? `${now} All ${m * n} pairs lie on ${found.length} ${found.length === 1 ? "ring" : "rings"}.` : `${now} ${m * n - k} pairs are not on a ring yet.`;
};
