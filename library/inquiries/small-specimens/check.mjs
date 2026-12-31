// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
let seed = 5;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, any = () => 6 * rnd() - 3, pt = () => [any(), any()], near = (a, b, e = 1e-7) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const same = (g, h) => assert(X.alike(g, h, 1e-6)), mul = (...g) => g.reduce((a, b) => X.after(a, b));
const line = (p, a) => X.mirror(p, [Math.cos(a), Math.sin(a)]), glide = (g) => g[0][0] * g[1][1] - g[0][1] * g[1][0] < 0;

// the box: only one way to sort the letters into points and lines fits the table
{
  const T = X.boxTable(), n = T.length;
  const rule = (k) => (a, b, v) => (a === "point" && b === "point" ? v === Infinity : a !== b ? v === 2 || v === Infinity : true);
  // two commuting lines are perpendicular; a line that commutes with one of them and is no point makes no 4 with the other
  const fits = [];
  for (let m = 0; m < 2 ** n; m++) {
    const kind = X.box.map((_, i) => ((m >> i) & 1 ? "line" : "point"));
    let ok = T.every((r, i) => r.every((v, j) => i === j || rule()(kind[i], kind[j], v)));
    // lines have directions modulo 180 degrees: 2 is 90, 4 is 45 or 135, infinity is parallel (0) here, since no other angle occurs with a letter k that makes 4 with three lines
    if (ok) {
      const lines = kind.flatMap((k, i) => (k === "line" ? [i] : [])), dirs = new Map();
      const walk = (i) => i === lines.length || [0, 45, 90, 135].some((d) => {
        if (lines.slice(0, i).some((j) => { const e = Math.abs(dirs.get(j) - d), v = T[lines[i]][j]; return !(v === 2 ? e === 90 : v === 4 ? e === 45 || e === 135 : e === 0); })) return false;
        dirs.set(lines[i], d);
        return walk(i + 1);
      });
      ok = walk(0);
    }
    if (ok) fits.push(kind.join());
  }
  assert.deepEqual(fits, [X.box.map((b) => b.kind).join()]);
  console.log("  ways to sort the box:", fits.length);
}

for (let k = 0; k < 500; k++) {
  const P = pt(), Q = pt(), R = pt(), O = pt(), a = 3 * rnd(), b = 3 * rnd(), c = 3 * rnd();
  // the dictionary
  same(mul(line(O, a), X.point(O)), mul(X.point(O), line(O, a)));
  assert(!X.alike(mul(line(O, a), X.point(P)), mul(X.point(P), line(O, a)), 1e-6));
  same(mul(line(P, a), line(P, a + Math.PI / 2)), X.point(P));
  same(mul(X.point(X.mid(P, Q)), X.point(P), X.point(X.mid(P, Q))), X.point(Q));
  // three mirrors through one point, and three parallel ones
  same(mul(line(O, a), line(O, b), line(O, c)), line(O, a - b + c));
  const w = mul(line(P, a), line(Q, a), line(R, a));
  assert(glide(w)); same(mul(w, w), X.none);
  // the middle lines of the sides, and the third fold as the product of three; the bisectors of the angles are not tested
  const u = X.middleLine(P, Q), v = X.middleLine(Q, R), M = X.crossing(u, v);
  near(X.far(M, P), X.far(M, R), 1e-5 * (1 + X.far(M, P)));
  if (X.far(M, P) < 50) same(mul(X.mirror(...v), X.mirror(...u), X.mirror(M, [P[0] - M[0], P[1] - M[1]])), X.mirror(...X.middleLine(P, R)));
  // three points
  same(mul(X.point(P), X.point(Q), X.point(R)), X.point([P[0] - Q[0] + R[0], P[1] - Q[1] + R[1]]));
  // five midpoints, four midpoints
  assert.equal(X.beside([164, 200], [156, 200]), "8 units to the left of"), assert.equal(X.beside([0, 0], [8, -1]), "8 units to the right of and 1 unit above");
  const five = [pt(), pt(), pt(), pt(), pt()], C = X.mid(P, X.round(P, five).at(-1));
  near(X.far(C, X.round(C, five).at(-1)), 0);
  const four = [P, Q, R, [P[0] - Q[0] + R[0], P[1] - Q[1] + R[1]]];
  near(X.far(O, X.round(O, four).at(-1)), 0);
  // between
  const r = any(), h2 = r * (1 - r);
  assert.equal(h2 > 0, r > 0 && r < 1);
}

// the numbers a + b sqrt 2
const num = () => [Math.floor(9 * rnd()) - 4, Math.floor(9 * rnd()) - 4], pair = () => [num(), num()];
for (let k = 0; k < 500; k++) {
  const x = num(), y = num(), [a, b, c] = [pair(), pair(), pair()], t = (p) => p.map(X.other);
  near(X.value(X.mul(x, y)), X.value(x) * X.value(y));
  assert.deepEqual(X.other(X.mul(x, y)).map((v) => v + 0), X.mul(X.other(x), X.other(y)).map((v) => v + 0));
  if (X.value(y)) near(X.value(X.mul(X.over(x, y), y)), X.value(x));
  if (a.join() === b.join()) continue;
  const f = X.see(t(X.foot(a, b, c))), g = X.see(X.foot(t(a), t(b), t(c)));
  near(f[0], g[0], 1e-5 * (1 + Math.abs(g[0]))); near(f[1], g[1], 1e-5 * (1 + Math.abs(g[1])));
}
near((X.R2 - 1) * (2 - X.R2), 3 * X.R2 - 4);
{ // a mark that may be covered: the midpoint of B = (1, −1 + √2) and C = (1, 2 − √2) on the left, and nothing of the kind on the right
  const B = [[1, 0], [-1, 1]], C = [[1, 0], [2, -1]], pts = [[B, "B"], [C, "C"]];
  assert.equal(X.sayCovered("midpoint", X.half(B, C), pts, 35 / 38), "On the left the midpoint lies very near B and C and may be covered. It is at (1, 0.5).");
  assert.equal(X.place([-1 / 3, 0]), "about (−0.33, 0)");
}
assert.equal(X.say([0, -1]), "−√2"); assert.equal(X.say([-1, 2]), "−1 + 2√2"); assert.equal(X.say([0, 0]), "0");

// the paper with fractions: a pair at the same distance is reached by a reflection with fractions, here (3,4) and (5,0)
{ const g = X.mirror([0, 0], [8, 4]); near(X.act(g, [3, 4])[0], 5); near(X.act(g, [3, 4])[1], 0); }
// the copy gag^-1 is the reflection in the line to which g carries a
for (let k = 0; k < 50; k++) { const p = pt(), a = 3 * rnd(), d = 360 * rnd(), q = pt(), t = X.turn(d), g = [t[0], t[1], q], back = X.turn(-d), inv = [back[0], back[1], X.act(back, [-q[0], -q[1]])]; same(mul(g, inv), X.none); same(mul(g, line(p, a), inv), line(X.act(g, p), a + (d * Math.PI) / 180)); }
// doubling the part that belongs to 5
{
  const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a)), whole = ([a, b]) => a % b === 0;
  const split = (a, b) => { let five = 1, n = b; while (n % 5 === 0) (n /= 5), (five *= 5); for (let u = 0; u < five; u++) if ((a - u * n) % five === 0) return [u, five, (a - u * n) / five, n]; };
  const f = ([a, b]) => { const [u, five, m, n] = split(a, b); return [2 * u * n + m * five, five * n]; }, mod = ([a, b]) => { const g = gcd(a, b), c = b / g; return `${(((a / g) % c) + c) % c}/${c}`; };
  assert.equal(mod(f([1, 5])), "2/5"); assert.equal(mod(f([1, 2])), "1/2");
  for (const b of [5, 15, 50, 60, 75]) { const seen = new Set(); for (let a = 0; a < b; a++) { seen.add(mod(f([a, b]))); assert.equal(whole(f([a, b])), a === 0); for (let c = 0; c < b; c++) { const [p, q] = [f([a, b]), f([c, b])]; assert.equal(mod(f([a + c, b])), mod([p[0] * q[1] + q[0] * p[1], p[1] * q[1]])); } } assert.equal(seen.size, b); }
}
for (const x of [-2, 0.5, 2]) for (const u of [-1.5, 1]) near([1, x, 1].reduce((s, v, i) => s + v * [1, u, -1 - x * u][i], 0), 0);
// the angle shown by the piece is a number at every setting, 0 for equal axes and 90 only for perpendicular ones
for (let x = -2; x <= 2; x += 0.5) for (let u = -2; u <= 2; u += 0.5) for (let y = -5; y <= 3; y += 0.25) { const t = X.axesAngle([1, x, 1], [1, u, y]); assert(t >= 0 && t <= 90); if (x === u && y === 1) near(t, 0, 1e-5); else assert(t > 0.5); assert.equal(Math.abs(t - 90) < 1e-9, 1 + x * u + y === 0); }
// the ball piece: from each start at most two half turns about axes 2 and 3 lead home, and the sixth axis exchanges the two thin ones
for (const f of [[1, -1], [-1, -1], [-1, 1]]) assert([2, 3].some((i) => X.ballHome(X.ballTurn(f, i)) || [2, 3].some((j) => X.ballHome(X.ballTurn(X.ballTurn(f, i), j)))));
for (const x of [-3, 0.4, 2]) X.halfTurn([0, 1, -1])([1, x, 0]).forEach((v, i) => near(-v, [1, 0, x][i]));

// the pentagon
{
  const s = (d) => Math.sin((d * Math.PI) / 180), c = (d) => Math.cos((d * Math.PI) / 180), w = 2 * s(72), v = 2 * s(144);
  near(w ** 4, 5 * w * w - 5); near(v ** 4, 5 * v * v - 5); near(2 * c(72), w * w - 3); near(2 * c(144), v * v - 3); near(v, w ** 3 - 3 * w); near((2 * c(144)) ** 2, 1 - 2 * c(144));
  const q = (X.far(X.corner(5, 0), X.corner(5, 2)) / X.far(X.corner(5, 0), X.corner(5, 1))) ** 2;
  near(q, (3 + Math.sqrt(5)) / 2); near(1 / q, (3 - Math.sqrt(5)) / 2);
}
assert.deepEqual([5, 7, 9].map(X.steps), [[1, 2], [1, 2, 3], [1, 2, 4]]);

// the dials
for (const d of Object.values(X.dials)) for (let k = 1; k < 61; k++) [d.left, d.right].forEach((x, i) => { const y = x * k; assert.equal(Math.abs(y - Math.round(y)) < 1e-9, X.isHome(d.home[i], k)); });

// the ball: half turns, and the axes that the text names
const half = (n) => { const l = n.reduce((s, x) => s + x * x, 0); return (v) => { const t = (2 * n.reduce((s, x, i) => s + x * v[i], 0)) / l; return v.map((x, i) => t * n[i] - x); }; };
const axis = (p, q) => { const c = [p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0]]; assert(Math.hypot(...c) < 1e-9 * (1 + Math.hypot(...p) * Math.hypot(...q)), `${p} ${q}`); };
axis(half([1, 1, 0])([1, 0, 0]), [0, 1, 0]); axis(half([1, 0, 0])([1, -1, 0]), [1, 1, 0]); axis(half([0, 0, 1])([1, 0, -1]), [1, 0, 1]); axis(half([0, 0, 1])([1, 1, 0]), [1, 1, 0]);
for (let k = 0; k < 50; k++) { const x = any(); axis(half([0, 1, -1])([1, x, 0]), [1, 0, x]); }

// how many motions, each nothing after two times, commute with each other: diagonal matrices with 1 and -1
for (let n = 1; n < 5; n++) assert.equal(2 ** n - 1, [1, 3, 7, 15][n - 1]);
// swaps: the things found again
for (const n of [3, 4, 5, 6]) {
  const sw = []; for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) sw.push([j, i]);
  const meet = (s, t) => s.filter((x) => t.includes(x)), third = (s, t) => [...s, ...t].filter((x) => !meet(s, t).includes(x)).sort((a, b) => a - b);
  const good = (A) => A.every((s, i) => A.every((t, j) => i <= j || (meet(s, t).length === 1 && !A.some((r) => r.join() === third(s, t).join()))));
  const all = [];
  for (let m = 1; m < 2 ** sw.length; m++) { const A = sw.filter((_, i) => (m >> i) & 1); if (A.length < n && good(A)) all.push(A); if (m > 40000) break; }
  if (n < 6) { const top = all.filter((A) => !sw.some((s) => !A.includes(s) && good([...A, s]))); assert.equal(top.length, n); top.forEach((A) => assert.equal(A.length, n - 1)); }
}
console.log("small-specimens: all numbers agree");
