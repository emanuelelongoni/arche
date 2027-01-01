// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
let seed = 5;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;

// three points: whatever one pulls, the sense stays, and two points can be brought home but never three
{
  let p = X.three.start.map((q) => [...q]);
  const s = Math.sign(X.area(...p));
  assert.equal(Math.sign(X.area(...X.three.goal)), -s);
  for (let k = 0; k < 20000; k++) {
    const i = Math.floor(3 * rnd()), to = rnd() < 0.4 ? X.three.goal[i] : [360 * rnd() - 180, 260 * rnd() - 130];
    p[i] = X.pull(p, i, to).to;
    assert(X.area(...p) * s >= 899);
    assert(X.home(p, X.three.goal).filter(Boolean).length < 3);
  }
  p = X.three.start.map((q) => [...q]);
    for (const [i, q] of [[2, [20, -130]], [0, X.three.goal[0]], [1, X.three.goal[1]]]) p[i] = X.pull(p, i, q).to;
  assert(/^Two/.test(X.threeWords(p, X.three.goal, true)));
}

// four points: fourteen rows, the two dark ones, and the equation
{
  const seen = new Set();
  for (let k = 0; k < 20000; k++) {
    const p = Array.from({ length: 4 }, () => [rnd(), rnd()]), [a, b, c, d] = X.triples.map((t) => X.area(...t.map((i) => p[i])));
    close(a - b + c - d, 0);
    seen.add(X.row(p));
  }
  assert.equal(seen.size, 14);
  assert.deepEqual(X.rows.filter((r) => !seen.has(r)).sort(), ["+−+−", "−+−+"].sort());
}

// four sticks: lengths kept, small steps, one or two circuits as the law says, the mirror image on the circuit or not
const sticks = (f) => {
  const [a, b, c, d] = f, ring = X.circuit(f, [1, 1]), len = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]);
  ring.forEach((s, i) => {
    close(len([a, 0], s.C), b, 1e-6), close(len(s.C, s.D), c, 1e-6), close(len(s.D, [0, 0]), d, 1e-6);
    assert(X.apart(s, ring[(i + 1) % ring.length]) < 0.4, `a jump for ${f}`);
  });
  // on a circuit a side changes only at the end with its door
  ring.forEach((s, i) => {
    const p = X.standing(s, a), q = X.standing(ring[(i + 1) % ring.length], a), [lo, hi] = X.reach(f);
    [1, 2].forEach((w) => p[w] !== q[w] && assert(X.doors(f)[p[0] > (lo + hi) / 2 ? 1 : 0] === w - 1));
  });
  const [low, high] = X.doors(f);
  assert.equal(low === high ? 2 : 1, X.pieces(f), String(f));
  const goal = X.mirror(ring[X.open(ring, a)]), best = Math.min(...ring.map((s) => X.apart(s, goal)));
  assert.equal(best < 0.1, X.pieces(f) === 1, `${f} ${best}`);
  // with the hinges alone one gets round
  const from = X.open(ring, a);
  let i = from, there = false;
  for (let j = 0; j <= ring.length && !there; j += 40) {
    for (const h of ["C", "D"]) i = X.descend(ring, i, (s) => len(s[h], ring[(from + j) % ring.length][h]));
    there = X.apart(ring[i], goal) < 0.25;
  }
  assert.equal(there, X.pieces(f) === 1, `the hinges lead to the wrong place for ${f}`);
};
assert.deepEqual(X.frames.map(X.pieces), [2, 1, 2, 1]);
X.frames.forEach(sticks);
let tested = 0;
for (let k = 0; k < 300; k++) {
  const f = Array.from({ length: 4 }, () => 1 + 5 * rnd()), s = f.reduce((x, y) => x + y), flat = [0, 1, 2, 3, 4, 5, 6, 7].some((m) => Math.abs(f.reduce((x, y, i) => x + (m & (1 << i) ? -y : y), 0)) < 0.3);
  if (Math.max(...f) < s / 2 && !flat) {
    const [low, high] = X.doors(f);
    assert.equal(low === high ? 2 : 1, X.pieces(f), String(f));
    tested++;
  }
}
assert.equal(tested, 222);

// roots: pull at random, the partners stay mirror images, the number of real ones is even; and the way to two real ones
{
  let s = X.rootsStart();
  const counts = new Set();
  for (let k = 0; k < 40000; k++) {
    const i = Math.floor(4 * rnd());
    const before = X.real(s), wasEqual = X.equal(s);
    s = X.pullRoot(s, i, [s.z[i][0] + rnd() - 0.5, s.z[i][1] + (rnd() - 0.5) * 0.8]);
    counts.add(X.real(s));
    if (X.real(s) < before) assert(wasEqual, "two roots have left the line without a meeting");
    s.mate.forEach((m, j) => m >= 0 && (assert.equal(s.mate[m], j), close(s.z[m][0], s.z[j][0]), close(s.z[m][1], -s.z[j][1])));
    s.mate.forEach((m, j) => m < 0 && assert.equal(s.z[j][1], 0));
  }
  assert.deepEqual([...counts].sort(), [0, 2, 4]);
  s = X.pullRoot(X.rootsStart(), 1, [0.5, 0]);
  assert(X.equal(s));
  s = X.pullRoot(s, 1, [0.5, 0.6]);
  assert.equal(X.real(s), 2);
  close(X.value(X.rootsStart(), 1), 2.7 * 1.6 * 0.5 * -0.6);
}

// the roads: friends with the rope can go, wagons cannot
{
  const n = X.last, reach = (from, to, ok) => {
    const seen = new Uint8Array((n + 1) ** 2), todo = [from];
    seen[from[0] * (n + 1) + from[1]] = 1;
    while (todo.length) {
      const [i, j] = todo.pop();
      if (i === to[0] && j === to[1]) return true;
      for (const [a, b] of [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [-1, -1], [1, -1], [-1, 1]]) {
        const x = i + a, y = j + b;
        if (x < 0 || y < 0 || x > n || y > n || seen[x * (n + 1) + y] || !ok(X.gap(x, y))) continue;
        seen[x * (n + 1) + y] = 1;
        todo.push([x, y]);
      }
    }
    return false;
  };
  assert(reach([0, 0], [n, n], (g) => g <= X.rope), "the friends cannot go");
  assert(!reach([0, n], [n, 0], (g) => g >= 2 * X.load), "the wagons pass");
  assert(X.gap(0, n) >= 2 * X.load);
  const most = Math.max(...Array.from({ length: n + 1 }, (_, i) => X.gap(i, i)));
  assert(most <= X.rope, `together they need ${most}`);
}

// the moth
close(Math.hypot(...X.moth(1)), 2), close(Math.hypot(...X.moth(2)), 1.5);
assert.equal(X.mothWords(1), "0 rounds flown. Time left: 1.00. The moth is 100 cm outside the circle.");
assert.equal(X.mothWords(2), "1 round flown. Time left: 0.50. The moth is 50 cm outside the circle.");
assert.equal(X.mothWords(1.99), "0.99 rounds flown. Time left: about 0.50. The moth is about 50 cm outside the circle.");
assert.equal(X.mothWords(11), "10 rounds flown. Time left: 1/1 024. The moth is about 9.1 cm outside the circle.");
// four clear signs, but one is too near to 0 for the drawing: the row is not lit
assert.equal(X.row([[-90, -70], [80, -95], [35, 60], [10, 35]]), "++++"); assert(X.row([[-90, -70], [80, -95], [35, 60], [10, 35]], 250).includes("0"));
close([1, 2, 3, 4, 5, 6].reduce((t, n) => t + 2 ** -n, 0), 1 - 2 ** -6);

// thirteen points: the same table, the third weight formula, the way never leaves out one half
{
  const one = X.table(X.thirteen(...X.one));
  assert.equal(X.all.length, 286);
  assert.deepEqual(X.changed(X.thirteen(...X.two)), []);
  assert.equal(X.onLine.length, 19);
  // the grey lines are those of the present picture
  assert.deepEqual(X.inLine(X.thirteen(...X.one)), X.onLine);
  assert.deepEqual(X.inLine(X.thirteen(...X.two)), X.onLine);
  const half = X.thirteen(0.5, 0.4, 0.4), now = X.inLine(half).map(String);
  assert(now.includes("8,11,12") && X.onLine.every((t) => now.includes(String(t))));
  assert.equal(String(X.changed(half)[0]), "2,7,8");
  assert.notEqual(one[X.all.findIndex((t) => String(t) === "8,11,12")], 0);
  const d = (p, t) => X.det(...t.map((i) => p[i - 1]));
  let same = 0;
  for (let k = 0; k < 60000; k++) {
    const [s, t, u] = [rnd(), rnd(), rnd() * 0.6], p = X.thirteen(s, t, u);
    close(d(p, [9, 12, 13]), u * (1 - 2 * s) * (1 - 2 * t + t * u - s * u));
    close((d(p, [5, 2, 3]) * d(p, [1, 2, 4])) / (d(p, [1, 2, 5]) * d(p, [4, 2, 3])), s, 1e-6);
    // the ruler
    for (const [n, a, b, c, e] of [[6, 2, 5, 1, 4], [8, 1, 7, 2, 4], [10, 7, 9, 3, 6], [11, 8, 9, 4, 5], [12, 1, 10, 4, 5], [13, 1, 11, 3, 6]]) close(d(p, [n, a, b]), 0), close(d(p, [n, c, e]), 0);
    const inside = X.changed(p).length === 0;
    same += inside;
    if (inside) assert(Math.abs(s - 0.5) > 1e-6 && (s < 0.5) === (t > 0.5));
    const A = s < 0.5 && t > 0.5 && u < Math.min(1 - t, (1 - t) ** 2 / s, (2 * t - 1) / (t - s)), B = s > 0.5 && t < 0.5 && u < Math.min(t, t ** 2 / (1 - s), (1 - 2 * t) / (s - t));
    assert.equal(inside, A || B, `${s} ${t} ${u}`);
  }
  assert(same > 1000);
  // the table is that of the points in the drawing, also where a total weight is negative; and where a total is 0 a point is lost
  const flat = (p) => p.map((w) => [(0.3 * w[0] * X.unit[0] + 2 * w[1] * X.unit[1] + w[2]) / X.total(w), (w[0] * X.unit[0] + 0.5 * w[1] * X.unit[1] + 3 * w[2]) / X.total(w)]);
  const side = Math.sign(X.area(...flat(X.thirteen(...X.one)).slice(0, 3)));
  const drawn = (p) => ((q) => X.all.map((t) => ((a) => (Math.abs(a) < 1e-7 ? 0 : side * Math.sign(a)))(X.area(...t.map((i) => q[i])))))(flat(p));
  for (const v of [X.one, X.two, [0.1, 0.1, 0.6]]) assert.deepEqual(X.table(X.thirteen(...v)).map((x) => x + 0), drawn(X.thirteen(...v)).map((x) => x + 0));
  assert.equal(X.changed(X.thirteen(0.1, 0.1, 0.6)).length, 76);
  assert.deepEqual(X.lost(X.thirteen(0.035, 0.063, 0.376)), [10]);
  assert.deepEqual([...X.lost(X.thirteen(...X.one)), ...X.lost(X.thirteen(...X.two))], []);
}

// what the drawing of the thirteen points cannot show is said
{
  const corners = [[20, 510], [620, 510], [278, 15]], view = [-20, -25, 660, 560];
  const say = (...v) => { const p = X.thirteen(...v); return X.unseen(p.map((w) => [0, 1].map((k) => w.reduce((s, x, i) => s + (x * X.unit[i] * corners[i][k]) / X.total(w), 0))), X.lost(p), view); };
  assert.equal(say(...X.one) + say(...X.two), "");
  assert.equal(say(0.1, 0.1, 0.6), " The points 11 and 13 lie outside this drawing. Some points coincide, or nearly: 7 with 10.");
  assert.equal(say(0.5, 0.2, 0.4), " Some points coincide, or nearly: 3 with 13 and 5 with 11.");
  assert.deepEqual([1 / 4, 1 / 3, 5 / 12, 7 / 12, 0.333].map(X.share), ["0.250", "1/3 ≈ 0.333", "5/12 ≈ 0.417", "7/12 ≈ 0.583", "0.333"]);
}

// painting: only the square without a line and the two discs can be painted without a seam
for (const [name, set] of Object.entries(X.sets)) {
  const h = set.cells.length, w = set.cells[0].length, colour = set.cells.map((r) => r.map(() => 0)), todo = [];
  outer: for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) if (set.cells[y][x]) { todo.push([x, y]); break outer; }
  // fill from one square as far as squares touch
  while (todo.length) {
    const [x, y] = todo.pop();
    if (!set.cells[y]?.[x] || colour[y][x]) continue;
    colour[y][x] = 1;
    if (!set.cut.includes(x + 1)) todo.push([x + 1, y]);
    if (!set.cut.includes(x)) todo.push([x - 1, y]);
    todo.push([x, y + 1], [x, y - 1]);
  }
  assert.equal(X.seams(set, colour).length, 0);
  assert.equal(/not in one piece/.test(X.paintWords(set, colour, 0)), ["split", "discs"].includes(name), name);
}

// three wires: the product of the signs belongs to the wires, and the mirror changes it
for (let k = 0; k < 2000; k++) {
  const v = () => [rnd() - 0.5, rnd() - 0.5, rnd() - 0.5], P = [v(), v(), v()], U = [v(), v(), v()], minus = (a, b) => a.map((x, i) => x - b[i]);
  const s = (p, u, i, j) => Math.sign(X.det(u[i], u[j], minus(p[j], p[i]))), all = (p, u) => s(p, u, 0, 1) * s(p, u, 0, 2) * s(p, u, 1, 2);
  assert.equal(s(P, U, 0, 1), s(P, U, 1, 0));
  assert.equal(all(P, U), all(P, [U[0].map((x) => -x), U[1], U[2]]));
  assert.equal(all(P, U), -all(...[P, U].map((l) => l.map(([x, y, z]) => [x, y, -z]))));
}

// problems: three circles for equal sticks, forms
for (let k = 0; k < 2000; k++) {
  const w = 6.28 * rnd(), C = [1 + Math.cos(w), Math.sin(w)], D = [C[0] - 1, C[1]];
  close(Math.hypot(...D), 1), close(Math.hypot(C[0] - D[0], C[1] - D[1]), 1);
  const [a, b, c] = [rnd() * 4 - 2, rnd() * 4 - 2, rnd() * 4 - 2], [x, y] = [rnd() - 0.5, rnd() - 0.5];
  close(a * (a * x * x + 2 * b * x * y + c * y * y), (a * x + b * y) ** 2 + (a * c - b * b) * y * y);
  const m = (a + c) / 2, e = (a - c) / 2;
  close(a * c - b * b, m * m - e * e - b * b);
}
