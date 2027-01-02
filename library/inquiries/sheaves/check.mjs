// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} ${b}`);
const bits = (n, k) => X.range(k).map((i) => (n >> i) & 1);

// three lamps
for (let m = 0; m < 8; m++) assert([0, 2].includes(X.differing([bits(m, 3)]).reduce((a, b) => a + b)));
for (const x of X.range(11)) for (const y of X.range(11)) for (const z of X.range(11)) {
  const w = [(x + z - y) / 2, (x + y - z) / 2, (y + z - x) / 2, 10 - (x + y + z) / 2], ok = x + y + z <= 20 && x <= y + z && y <= x + z && z <= x + y;
  assert.equal(w.every((v) => v >= 0), ok);
  near(w[0] + w[1], x), near(w[1] + w[2], y), near(w[0] + w[2], z);
}

// ears
const sets = (k) => X.patterns[k][2].map((s) => [...s]);
assert.deepEqual(["row", "ring", "three", "four", "star"].map((k) => X.safe(sets(k))), [true, false, false, true, false]);
for (let m = 1; m < 2 ** 10; m += 7) assert(X.safe(X.cells(5).filter((_, i) => (m >> i) & 1).map(([a, b]) => X.range(b - a + 1, a))));
// reports that see all lamps but one: agree in pairs, no common evening
for (const k of [4, 5, 6]) {
  const even = X.range(2 ** k).map((m) => bits(m, k)).filter((v) => X.range(k).every((i) => (v.reduce((a, b) => a + b) - v[i]) % 2 === 0));
  assert.deepEqual(even.map((v) => new Set(v).size), even.map(() => 1));
}

// ridges
const number = (k, w) => X.turned(X.pictures[k], X.pictures[k][3][w], 2 * Math.PI) / Math.PI;
for (const [k, want] of Object.entries({ loop: [1], triangle: [-1], circles: [2], finger: [1, -1, 0], another: [2, -1, 0] })) want.forEach((v, w) => near(number(k, w), v, 1e-6));

// the cube: a third of a turn round a corner, twelve ways on the first square
const key = (c) => `${c.top}${c.south}`, go = (c, ways) => ways.reduce(X.roll, c), corner = ["right", "up", "left", "down"];
assert(X.same(go(X.start, ["right", "left"]), X.start));
assert(!X.same(go(X.start, corner), X.start) && !X.same(go(X.start, [...corner, ...corner]), X.start) && X.same(go(X.start, [...corner, ...corner, ...corner]), X.start));
{
  const seen = new Map([[`${key(X.start)} 0`, X.start]]), todo = [[X.start, 0]];
  while (todo.length) {
    const [c, p] = todo.pop();
    for (const w in X.STEP) { const d = X.roll(c, w), k = `${key(d)} ${1 - p}`; if (!seen.has(k)) seen.set(k, d), todo.push([d, 1 - p]); }
  }
  assert.equal([...seen.keys()].filter((k) => k.endsWith(" 0")).length, 12);
  // and all twelve on an endless board when it is back on the very same square
  const home = new Set([key(X.start)]), from = [X.start], trips = [corner, ["up", "right", "down", "left"], ["left", "up", "right", "down"], ["right", "down", "left", "up"], ["down", "left", "up", "right"]];
  while (from.length) { const c = from.pop(); for (const t of trips) { const d = go(c, t); if (!home.has(key(d))) home.add(key(d)), from.push(d); } }
  assert.equal(home.size, 12);
}
// the tetrahedron: names modulo 2
for (const t of [[[0, 0], [1, 0], [0, 1]], [[1, 1], [1, 0], [0, 1]]]) for (let i = 0; i < 3; i++) {
  const [r, p, q] = [t[i], t[(i + 1) % 3], t[(i + 2) % 3]], n = (v) => v.map((a) => ((a % 2) + 2) % 2).join("");
  assert.equal(new Set([r, p, q, [p[0] + q[0] - r[0], p[1] + q[1] - r[1]]].map(n)).size, 4);
}

// the round table
for (let a = 0; a < 64; a++) for (let b = 0; b < 64; b++) if (a !== b) for (let c = 0; c < 64; c++) if (b !== c) assert.notEqual(X.renumber(a, b), X.renumber(b, c));
for (let k = 1; k < 9; k++) { let m = 0; for (let a = 0; a < 2 ** k; a++) for (let b = 0; b < 2 ** k; b++) if (a !== b) m = Math.max(m, X.renumber(a, b)); assert.equal(m, 2 * k - 1); }
assert(10n ** 80n < 2n ** 266n && 10n ** 80n > 2n ** 265n);
{ let d = 266, n = 0, top; do (top = 2 * d - 1), (d = top.toString(2).length), n++; while (top > 5); assert.equal(n, 5); }
for (let s = 0; s < 300; s++) { let xs = X.seats(12, 1000, X.dice(s)); for (let r = 0; r < 4; r++) { xs = X.round(xs); xs.forEach((x, i) => assert.notEqual(x, xs[(i + 1) % 12])); } assert(xs.every((x) => x < 6)); }
assert.equal(String(2n ** 256n).length, 78);
assert(2n ** 256n < 10n ** 80n);

// rules for windows of two: two colours work up to 4 and not up to 5
const works = (n) => { const all = X.cells(n); for (let m = 0; m < 2 ** all.length; m++) { const c = new Map(all.map((p, i) => [p.join(), (m >> i) & 1])); if (!X.clashes(n, (x, y) => c.get(`${x},${y}`)).length) return true; } return false; };
assert(works(3) && works(4) && !works(5));
for (const c of [1, 2, 3, 4]) assert.equal(X.clashes(2 ** c, (x, y) => 31 - Math.clz32((x - 1) ^ (y - 1))).length, 0);

// four and five people
for (const [k, m] of [[3, 2], [4, 4], [5, 6]]) assert.equal(Math.max(...X.range(k + 1).map((a) => a * (k - a))), m);
