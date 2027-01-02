// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} ${b}`);

// the lamps
X.shares(X.SCREEN, X.pure(500)).forEach((v, i) => near(v, [-0.66, 1.22, 0.45][i], 0.006));
for (const n of [460, 500, 560, 600]) { const w = X.shares(X.SCREEN, X.pure(n)); near(w[0] + w[1] + w[2], 1); [0, 1].forEach((c) => near(w.reduce((s, v, i) => s + v * X.SCREEN[i][c], 0), X.pure(n)[c])); }
for (const p of X.SCREEN) assert.equal(X.onMap(p), p);

// the car, and the centre of gravity
near((8 ** 3 + 12 ** 3) / (2 * 10 ** 3), 1.12);
for (const a of [1, 2]) for (const b of [0, 1, 3]) for (const c of [0, 1, 4]) { const [x, y] = X.centre([a, b, c]); assert(y >= X.bent(x) - 1e-9); }
{ const [x, y] = X.centre([1, 0, -0.15]); assert(y < X.bent(x)); }

// corners, rows of averages, and the rule with negative weights
const r = X.dice(3);
for (let k = 0; k < 400; k++) {
  const ps = X.range(6).map(() => [r() * 9, r() * 9]), at = (l) => X.changes(l.map(([x, y]) => y - 4.5 - (x - 4.5) * 0.3)), long = (l) => l.reduce((s, p, i) => s + (i ? Math.hypot(p[0] - l[i - 1][0], p[1] - l[i - 1][1]) : 0), 0);
  let now = ps;
  for (let i = 0; i < 4; i++) { const next = X.saw(now); assert(at(next) <= at(now)); assert(long(next) <= long(now) + 1e-9); now = next; }
  const b = X.range(7).map(() => r() - 0.5), val = (t) => { let c = b; while (c.length > 1) c = c.slice(1).map((v, i) => (1 - t) * c[i] + t * v); return c[0]; };
  assert(X.changes(X.range(200, 1).map((i) => val(i / 201))) <= X.changes(b));
}
near(X.through([[0, 0], [1, 0], [2, 0], [3, 1]])[3][1], -1 / 16);

// the nets: the count of the triangles, no crossing at rest, the turns
for (const s of [262, 48, 37, 76]) {
  const n = X.net(s);
  assert.equal(n.T.length, 2 * 9 + 8 - 2);
  for (let k = 0; k < 20; k++) {
    const pos = X.rest(n, n.E.map(() => 0.05 + r() * r() * 5));
    assert.equal(X.crossings(n, pos).n, 0);
    const a = 7 * r(), h = pos.map(([x, y]) => x * Math.cos(a) + y * Math.sin(a)), c = h.map(() => 0);
    for (const t of n.T) { const [, v] = [...t].sort((x, y) => h[x] - h[y]); c[v]++; }
    assert(c.slice(8).every((v) => v === 2));
    assert.deepEqual([...c.slice(0, 8)].sort(), [0, 0, 1, 1, 1, 1, 1, 1]);
  }
}
// the cube
const cube = { P: [...[[1, 1], [-1, 1], [-1, -1], [1, -1]], ...X.range(4).map(() => [0, 0])] };
cube.P.slice(0, 4).forEach((p, i) => { const q = (j) => cube.P[j % 4].map((v) => v / 3); [0, 1].forEach((c) => near(q(i)[c] * 3, p[c] + q(i + 1)[c] + q(i + 3)[c])); });

// averages
assert.equal(X.sums(X.SETS.three, 4).length, 15);

// twenty fair groups are possible
assert(X.GROUPS.every((g) => X.gap([..."0001101001011001001111100"].reverse().map((v) => v === "1"), g) === 1));
for (let p = 0; p < 25; p++) assert.equal(X.GROUPS.filter((g) => g.includes(p)).length, 4);

// your turn
assert(9 / 10 > 72 / 90 && 30 / 90 > 2 / 10 && 39 / 100 < 74 / 100);
const p = (t) => t ** 3 + 3 * t * t * (1 - t) - 6 * t * (1 - t) ** 2 + (1 - t) ** 3;
near(p(0.5), -1 / 8);
