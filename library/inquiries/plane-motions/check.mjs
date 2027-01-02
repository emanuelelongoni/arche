// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const same = (p, q, e = 1e-9) => p.forEach((x, i) => close(x, q[i], e));
const random = X.dice(5), pt = (s = 5) => [s * (random() - 0.5), s * (random() - 0.5)], any = (a, b) => a + (b - a) * random();
const mirror = (p, t) => X.glide(p, t, 0), after = (...m) => m.reduce(X.then_);

for (let k = 0; k < 60; k++) {
  const [A, B, C, P, Q] = [pt(), pt(), pt(), pt(), pt()], a = any(0.2, 2.8), b = any(0.2, 2.8), t = any(0, 6);
  // motions keep distances, and two mirrors make a turn or a shift
  for (const m of [X.turn(A, a), X.glide(A, a, b), X.shift(a, b)]) close(X.dist(X.go(m, P), X.go(m, Q)), X.dist(P, Q));
  same(X.go(after(mirror(C, t), mirror(C, t + a)), P), X.go(X.turn(C, 2 * a), P));
  const n = [-Math.sin(t), Math.cos(t)], far = [C[0] + a * n[0], C[1] + a * n[1]];
  same(X.go(after(mirror(C, t), mirror(far, t)), P), [P[0] + 2 * a * n[0], P[1] + 2 * a * n[1]]);
  // three mirrors: a glide, all middles on one line in its direction
  const three = after(mirror(A, a), mirror(B, b), mirror(C, t)), mid = (p) => X.middle(p, X.go(three, p)), [M, N, O] = [mid(P), mid(Q), mid(A)];
  close((N[0] - M[0]) * (O[1] - M[1]) - (N[1] - M[1]) * (O[0] - M[0]), 0);
  // a turn: the middles are the picture, turned by half the angle and smaller by the cosine of the half
  const R = X.turn(C, a), h = X.middle(P, X.go(R, P)), half = X.go(X.turn(C, a / 2), P);
  same(h, [C[0] + Math.cos(a / 2) * (half[0] - C[0]), C[1] + Math.cos(a / 2) * (half[1] - C[1])]);
  // angles add up, and where the centre is
  const w = Math.atan2(B[1] - A[1], B[0] - A[0]), both = after(X.turn(A, a), X.turn(B, b)), l = w - a / 2, r = w + b / 2;
  const D = Math.cos(l) * Math.sin(r) - Math.sin(l) * Math.cos(r), s = ((B[0] - A[0]) * Math.sin(r) - (B[1] - A[1]) * Math.cos(r)) / D, Z = [A[0] + s * Math.cos(l), A[1] + s * Math.sin(l)];
  same(X.go(both, Z), Z, 1e-6), same(X.go(both, P), X.go(X.turn(Z, a + b), P), 1e-6);
  // the brooch: the commutator of a third and a half turn is a shift that is not 0
  const f = X.turn(A, (2 * Math.PI) / 3), g = X.turn(B, Math.PI), c = after(f, g, X.turn(A, (-2 * Math.PI) / 3), g), v = X.go(c, [0, 0]);
  same(X.go(c, P), [P[0] + v[0], P[1] + v[1]]);
  assert(Math.hypot(...v) > 1e-6);
  // the treasure stays, on the left of the way from the oak to the pine (the second axis points down in the picture)
  const one = X.island(A, B, P).gold, two = X.island(A, B, Q).gold;
  same(one, two), close(X.dist(one, A), X.dist(one, B)), close(X.dist(one, A) * Math.SQRT2, X.dist(A, B));
  assert((B[0] - A[0]) * (one[1] - A[1]) - (B[1] - A[1]) * (one[0] - A[0]) < 0);
  // Morley
  const S = X.thirds(A, B, C), sides = [X.dist(S[0], S[1]), X.dist(S[1], S[2]), X.dist(S[2], S[0])];
  close(sides[0], sides[1], 1e-7), close(sides[1], sides[2], 1e-7);
  // four squares
  const sq = (p, q) => [(p[0] + q[0] + q[1] - p[1]) / 2, (p[1] + q[1] - q[0] + p[0]) / 2], K = sq(A, B), L = sq(B, C), U = sq(C, P), W = sq(P, A);
  close((U[0] - K[0]) * (W[0] - L[0]) + (U[1] - K[1]) * (W[1] - L[1]), 0), close(X.dist(K, U), X.dist(L, W));
  // the small copy
  const m = [0, 1].map((x) => (x ? X.turn(A, a) : X.glide(A, a, b)).map((y) => 0.9 * y));
  for (const q of m) {
    let z = P;
    for (let i = 0; i < 400; i++) z = X.go(q, z);
    same(X.go(q, z), z);
  }
}

// the identity of Connes
const mul = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c], add = (...l) => l.reduce(([a, b], [c, d]) => [a + c, b + d]), neg = ([a, b]) => [-a, -b], inv = ([a, b]) => [a / (a * a + b * b), -b / (a * a + b * b)];
const j = [-0.5, Math.sqrt(3) / 2], j2 = mul(j, j), ONE = [1, 0];
for (let k = 0; k < 40; k++) {
  const a1 = pt(), a2 = pt(), a3 = mul(j, inv(mul(a1, a2))), a = [a1, a2, a3], b = [pt(), pt(), pt()];
  const map = (i) => [a[i], b[i]], then_ = ([a, b], [c, d]) => [mul(c, a), add(mul(c, b), d)], fix = ([a, b]) => mul(b, inv(add(ONE, neg(a))));
  const first = (g, f) => then_(map(g), map(f)), P = fix(first(1, 0)), Q = fix(first(2, 1)), R = fix(first(0, 2));
  const all = [2, 2, 2, 1, 1, 1, 0, 0, 0].map(map).reduce(then_);
  same(all[0], ONE, 1e-6);
  const right = [neg(j), a1, a1, a2, ...a.map((x) => add(x, neg(j))), add(P, mul(j, Q), mul(j2, R))].reduce(mul);
  same(all[1], right, 1e-5 * (1 + Math.hypot(...right)));
}

// rods
for (const f of [0, 1]) for (const g of [0, 1]) {
  const one = X.rhombus([0, 0], 1, f), two = X.rhombus([0, 0], 1 + X.lean, g), gap = X.dist(one.far, two.far);
  close(gap, f && g ? 0 : f || g ? Math.sqrt(3) : 1);
  for (const { sides, far } of [one, two]) for (const [p, q] of [[[0, 0], sides[0]], [[0, 0], sides[1]], sides, [sides[0], far], [sides[1], far]]) close(X.dist(p, q), 1);
}
// steps of length 1 with fractions as coordinates have odd denominators
for (let r = 1; r < 300; r++) for (let p = 0; p <= r; p++) {
  const q = Math.sqrt(r * r - p * p), gcd = (a, b) => (b ? gcd(b, a % b) : a);
  if (Number.isInteger(q) && gcd(gcd(p, q), r) === 1) assert(r % 2);
}

// half turns make a screw by twice the angle and twice the distance
for (let k = 0; k < 20; k++) {
  const p = [...pt(), any(-2, 2)], h = any(-1, 1), t = any(0, 3), d = any(0, 1), a = any(0, 1.5), q = X.half(h + d, t + a)(X.half(h, t)(p));
  same(q, [...X.go(X.turn([0, 0], 2 * a), p), p[2] + 2 * d]);
}

// lists without names
const one = [[0, 0], [1, 0], [0, 1], [2, 2]], two = [[0, 0], [0, 1], [1, 2], [2, 2]];
assert.deepEqual(X.squares(one), X.wanted), assert.deepEqual(X.squares(two), X.wanted);
assert(X.shares(one) && !X.shares(two));
{
  // every solution on the grid is one of the two kinds up to a motion: the pattern of the distances decides
  const all = [0, 1, 2].flatMap((x) => [0, 1, 2].map((y) => [x, y])), seen = { true: 0, false: 0 };
  for (let m = 0; m < 512; m++) {
    const c = all.filter((_, i) => m & (1 << i));
    if (c.length === 4 && String(X.squares(c)) === String(X.wanted)) seen[X.shares(c)]++;
  }
  assert(seen.true && seen.false);
}
const D = (m) => String(X.differences(m)), flip = (m) => m.map((x) => m.at(-1) - x).reverse();
assert.equal(D([0, 1, 2, 6, 8, 11]), D([0, 1, 6, 7, 9, 11])), assert.equal(X.differences([0, 1, 2, 6, 8, 11]).length, 15);
for (let L = 3; L <= 11; L++) {
  const seen = new Map();
  let pairs = 0;
  for (let m = 0; m < 1 << (L - 1); m++) {
    const s = [0, ...Array.from({ length: L - 1 }, (_, i) => i + 1).filter((i) => m & (1 << (i - 1))), L], name = [String(s), String(flip(s))].sort()[0], d = D(s);
    if (seen.has(d) && seen.get(d) !== name) pairs++;
    seen.set(d, name);
  }
  assert.equal(pairs > 0, L === 11, `length ${L}`);
}
const U = [0, 1, 3], V = [0, 4, 12], up = (a, b) => a - b, M = U.flatMap((u) => V.map((v) => u + v)).sort(up), N = U.flatMap((u) => V.map((v) => u - v + 12)).sort(up);
assert.deepEqual(M, [0, 1, 3, 4, 5, 7, 12, 13, 15]), assert.deepEqual(N, [0, 1, 3, 8, 9, 11, 12, 13, 15]), assert.deepEqual(flip(N), [0, 2, 3, 4, 6, 7, 12, 14, 15]), assert.equal(D(M), D(N));

// streets: eight linear maps with small entries (a half is allowed) keep the length
{
  let n = 0;
  const v = [-1, -0.5, 0, 0.5, 1], len = (x, y) => Math.abs(x) + Math.abs(y);
  for (const a of v) for (const b of v) for (const c of v) for (const d of v) {
    const ok = [[1, 0], [0, 1], [1, 1], [1, -1], [2, 1]].every(([x, y]) => len(a * x + c * y, b * x + d * y) === len(x, y));
    n += ok;
  }
  assert.equal(n, 8);
}
