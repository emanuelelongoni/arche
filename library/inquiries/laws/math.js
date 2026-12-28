// The mathematics of the pieces of "The word in the middle", without a page.

// The word in the middle: a table T[x][y] of numbers or null.
export const NAMES = ["A", "B", "C", "D"];
export const blank = (n) => Array.from({ length: n }, () => Array(n).fill(null));
export const cases = (T) => {
  const n = T.length, bad = [], at = (a, b) => (a === null || b === null ? null : T[a][b]);
  let right = 0;
  for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) for (let z = 0; z < n; z++) {
    const v = at(T[x][y], T[y][z]);
    if (v === y) right++;
    else if (v !== null) bad.push([x, y, z]);
  }
  return { right, bad, all: n ** 3 };
};
export const middleSays = (T) => {
  const { right, bad, all } = cases(T), N = (i) => NAMES[i];
  if (right === all) return `The sentence is right in all ${all} cases.`;
  const [x, y, z] = bad[0] ?? [];
  const why = bad.length ? ` Wrong in ${bad.length}, for instance for $x = ${N(x)}$, $y = ${N(y)}$, $z = ${N(z)}$: the machine gives $${N(T[T[x][y]][T[y][z]])}$, not $${N(y)}$.` : " In the others a field is still empty.";
  return `Right in ${right} of ${all} cases.${why}`;
};
export const words = () => { // two letters each, for the numbers 0 to 3
  const w = [[0, 0], [0, 1], [1, 0], [1, 1]];
  return w.map((x) => w.map((y) => 2 * x[1] + y[0]));
};

// Groups of three
export const pairsOf = ([a, b, c]) => [[a, b], [a, c], [b, c]].map((p) => p.sort((u, v) => u - v).join());
export const met = (groups, a) => new Set(groups.filter((g) => g.includes(a)).flat().filter((v) => v !== a));
export const clash = (groups, g) => { const old = new Set(groups.flatMap(pairsOf)); return pairsOf(g).find((p) => old.has(p)); };
export const thirdsSay = (n, groups, chosen) => {
  const left = (n * (n - 1)) / 2 - 3 * groups.length;
  if (!left) return `All ${(n * (n - 1)) / 2} pairs are together exactly once, in ${groups.length} groups.`;
  if (chosen.length) {
    const a = chosen[0], todo = n - 1 - met(groups, a).size;
    return `${a + 1} still has to meet ${todo} ${todo === 1 ? "other" : "others"}. ${left} pairs are left.`;
  }
  return `${groups.length} ${groups.length === 1 ? "group" : "groups"}, ${left} pairs are left.`;
};

// Chains for the law x(yx) = y. An expression is a letter or a pair.
export const START = [["x", "y"], "x"], GOAL = "y", MOST = 9;
export const same = (p, q) => JSON.stringify(p) === JSON.stringify(q);
export const size = (t) => (typeof t === "string" ? 1 : size(t[0]) + size(t[1]));
export const show = (t, top = true) => (typeof t === "string" ? t : top ? show(t[0], false) + show(t[1], false) : `(${show(t[0], false)}${show(t[1], false)})`);
export const parts = (t, way = []) => [way, ...(typeof t === "string" ? [] : [0, 1].flatMap((i) => parts(t[i], [...way, i])))];
export const get = (t, way) => way.reduce((s, i) => s[i], t);
export const put = (t, way, v) => (way.length ? t.map((s, i) => (i === way[0] ? put(s, way.slice(1), v) : s)) : v);
/** u(vu) becomes v. */
export const shorter = (t) => (typeof t !== "string" && typeof t[1] !== "string" && same(t[0], t[1][1]) ? t[1][0] : null);
export const longer = (v, u) => [u, [v, u]];
export const chainSays = (t, steps) => (same(t, GOAL) ? `You have come to $y$ in ${steps} ${steps === 1 ? "step" : "steps"}. So $(xy)x = y$ follows.` : `${steps} ${steps === 1 ? "step" : "steps"} so far.`);

// Drawings of ropes. The curve is closed and z is the height.
const c = Math.cos, s = Math.sin;
const clover = (t) => [s(t) + 2 * s(2 * t), c(t) - 2 * c(2 * t)];
export const ROPES = [
  { name: "Clover leaf", at: (t) => [...clover(t), -s(3 * t)] },
  { name: "The same shadow", at: (t) => [...clover(t), t], from: 0.35 },
  { name: "Figure eight", at: (t) => [(2 + c(2 * t)) * c(3 * t), (2 + c(2 * t)) * s(3 * t), s(4 * t)] },
];
/** Points, crossings {over, under, at} and arcs. An arc is a list of points; a crossing knows its upper arc and its two lower ones. */
export function drawing(rope, N = 720) {
  const p = Array.from({ length: N }, (_, i) => rope.at((rope.from ?? 0) + (2 * Math.PI * i) / N)), X = [];
  for (let i = 0; i < N; i++) for (let j = i + 2; j < N; j++) {
    if (i === 0 && j === N - 1) continue;
    const [a, b, q, r] = [p[i], p[(i + 1) % N], p[j], p[(j + 1) % N]];
    const d = (b[0] - a[0]) * (r[1] - q[1]) - (b[1] - a[1]) * (r[0] - q[0]);
    if (!d) continue;
    const u = ((q[0] - a[0]) * (r[1] - q[1]) - (q[1] - a[1]) * (r[0] - q[0])) / d, v = ((q[0] - a[0]) * (b[1] - a[1]) - (q[1] - a[1]) * (b[0] - a[0])) / d;
    if (u < 0 || u >= 1 || v < 0 || v >= 1) continue;
    X.push({ at: [a[0] + u * (b[0] - a[0]), a[1] + u * (b[1] - a[1])], over: a[2] > q[2] ? i : j, under: a[2] > q[2] ? j : i });
  }
  X.sort((a, b) => a.under - b.under);
  const m = X.length, arcOf = (i) => { const k = X.findIndex((x) => i <= x.under); return k < 0 ? 0 : k; }; // arc k ends at crossing k
  const arcs = X.map((x, k) => { const from = X[(k + m - 1) % m].under + 1, len = (x.under - from + N) % N; return Array.from({ length: len + 1 }, (_, i) => p[(from + i) % N]); });
  return { arcs, crossings: X.map((x, k) => ({ at: x.at, over: arcOf(x.over), low: [k, (k + 1) % m] })) };
}
export const third = (a, b, n) => (((2 * a - b) % n) + n) % n;
export const wrong = (d, col, n) => d.crossings.filter((x) => third(col[x.over], col[x.low[0]], n) !== col[x.low[1]]);
export const colourings = (d, n) => {
  let k = 0;
  for (let v = 0; v < n ** d.arcs.length; v++) if (!wrong(d, d.arcs.map((_, i) => Math.floor(v / n ** i) % n), n).length) k++;
  return k;
};
export const ropeSays = (d, col, n) => {
  const w = wrong(d, col, n).length, many = new Set(col).size, all = d.crossings.length;
  if (w) return `The rule fails at ${w} of ${all} crossings.`;
  return many === 1 ? `The rule holds at all ${all} crossings. But there is only one colour.` : `The rule holds at all ${all} crossings, with ${many} colours.`;
};

// The three moves. `mul` is the table.
export const TABLES = [
  { name: "$ab = 2a - b$", mul: (a, b) => third(a, b, 3) },
  { name: "$ab = a + b$", mul: (a, b) => (a + b) % 3 },
  { name: "$ab = b$", mul: (a, b) => b },
  { name: "$ab = a$", mul: (a) => a },
];
/** The colours of the last ends, left and right. */
export const ends = (move, [a, b, x], m) => (move === 1 ? [m(a, a), a] : move === 2 ? [m(a, m(a, b)), b] : [m(a, m(b, x)), m(m(a, b), m(a, x))]);
export const COLOURS = ["blue", "red", "yellow"];
export const movesSay = (move, col, m) => {
  const [l, r] = ends(move, col, m), all = [];
  for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) for (let x = 0; x < 3; x++) all.push(ends(move, [a, b, x], m));
  const good = all.every(([u, v]) => u === v);
  return `${l === r ? `The end is ${COLOURS[l]} on both sides.` : `The end is ${COLOURS[l]} on the left and ${COLOURS[r]} on the right.`} ${good ? "With this table that never goes wrong for this move." : l === r ? "With other colours this table fails here." : "This table does not survive the move."}`;
};

// Tables from a single thing; numbers from 1, row 0 and column 0 are empty.
export function laver(N) {
  const T = Array.from({ length: N + 1 }, () => Array(N + 1).fill(0));
  for (let b = 1; b <= N; b++) T[N][b] = b;
  for (let a = N - 1; a > 0; a--) {
    T[a][1] = a + 1;
    for (let b = 1; b < N; b++) T[a][b + 1] = T[T[a][b]][a + 1];
  }
  return T;
}
export const fails = (T) => {
  const N = T.length - 1;
  let k = 0;
  for (let a = 1; a <= N; a++) for (let b = 1; b <= N; b++) for (let x = 1; x <= N; x++) if (T[a][T[b][x]] !== T[T[a][b]][T[a][x]]) k++;
  return k;
};
export const beginning = (T, a) => T[a].slice(1, T[a].indexOf(T.length - 1, 1) + 1);
export const laverSays = (T, a) => {
  const N = T.length - 1, k = fails(T), b = beginning(T, a);
  return `$N = ${N}$: the law ${k ? `fails in ${k} of ${N ** 3} cases` : `holds in all ${N ** 3} cases`}. Row ${a} begins again after ${b.length} ${b.length === 1 ? "number" : "numbers"}: $${b.length > 9 ? [...b.slice(0, 6), "\\dots", N].join(", ") : b.join(", ")}$.`;
};

// The world with twelve things, after S. Burris and K. Yeats
export const THINGS = [..."1234abcdefgh"];
const read = (rows) => rows.split(" ").map((r) => [...r].map((v) => THINGS.indexOf(v)));
export const PLUS = read("234423d33334 344434344444 444444444444 444444444444 2344b4b3h334 344444444444 d344b4b33334 344434344444 3444h43443h4 344434343434 34443434h344 444444444444");
export const TIMES = read("1234abcdefgh 2444b4b44444 344444444444 444444444444 ab44cbcbh444 b444b4b44444 cb44cbcb4444 d444b4b44444 e444h44444h4 f44444444444 g4444444h444 h44444444444");
export const POWER = read("111111111111 24444444f444 3444e444g4eh 444444444444 accccccccccc b44444444444 cccccccccccc d444f4444444 e4444444h444 f44444444444 g444h44444h4 h44444444444");
/** All steps of Wilkie's equation for things x and y. */
export const wilkie = (x, y) => {
  const p = (a, b) => PLUS[a][b], t = (a, b) => TIMES[a][b], e = (a, b) => POWER[a][b], x2 = e(x, 1), x3 = e(x, 2), x4 = e(x, 3);
  const P = p(0, x), Q = p(P, x2), R = p(0, x3), Z = p(p(0, x2), x4);
  const l1 = e(p(e(P, y), e(Q, y)), x), l2 = e(p(e(R, x), e(Z, x)), y), r1 = e(p(e(P, x), e(Q, x)), y), r2 = e(p(e(R, y), e(Z, y)), x);
  return { P, Q, R, S: Z, l1, l2, r1, r2, left: t(l1, l2), right: t(r1, r2) };
};
export const schoolSays = (x, y) => {
  const { left, right } = wilkie(x, y), n = (k) => THINGS[k];
  return left === right ? `Both sides are $${n(left)}$.` : `The left side is $${n(left)}$ and the right side is $${n(right)}$. Here the equation fails.`;
};
