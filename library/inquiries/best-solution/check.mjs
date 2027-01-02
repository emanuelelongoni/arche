// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
let seed = 7;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
const any = (l) => l[Math.floor(rnd() * l.length)];
const equal = (a, b) => assert.deepEqual([...a].sort((x, y) => x - y), [...b].sort((x, y) => x - y));

// fire: order, smallest quiet set, border, rectangles, seven and eight
const diagonal = Array.from({ length: 8 }, (_, i) => 9 * i);
assert.equal(X.burnt(diagonal, 8).size, 64);
for (let go = 0; go < 300; go++) {
  const n = 3 + (go % 6), lit = Array.from({ length: n }, () => Math.floor(rnd() * n * n)), end = X.burnt(lit, n);
  equal(end, X.burnt(lit, n, any));
  assert(X.edge(end, n) <= X.edge(new Set(lit), n));
  // no 2 by 2 square with a burning diagonal or three burning fields, unless all four burn
  for (let r = 0; r < n - 1; r++) for (let c = 0; c < n - 1; c++) {
    const q = [r * n + c, r * n + c + 1, (r + 1) * n + c + 1, (r + 1) * n + c].map((f) => end.has(f)), k = q.filter(Boolean).length;
    assert(k === 4 || k < 2 || (k === 2 && !(q[0] && q[2]) && !(q[1] && q[3])));
  }
}
{ // on a 4 by 4 board: the end is what all quiet sets round the lit fields have in common
  const quiet = [];
  for (let m = 0; m < 65536; m++) { const s = new Set(Array.from({ length: 16 }, (_, i) => i).filter((i) => (m >> i) & 1)); if (!X.threatened(s, 4).length) quiet.push(s); }
  for (let go = 0; go < 30; go++) { const lit = [0, 0, 0, 0].map(() => Math.floor(rnd() * 16)); equal(X.burnt(lit, 4), Array.from({ length: 16 }, (_, i) => i).filter((i) => quiet.every((q) => !lit.every((c) => q.has(c)) || q.has(i)))); }
  for (let m = 0; m < 65536; m++) { const s = Array.from({ length: 16 }, (_, i) => i).filter((i) => (m >> i) & 1); if (s.length === 3) assert(X.burnt(s, 4).size < 16); }
}
// lamps: the law, for all collections on two and three lamps, and their number
for (const [n, many] of [[1, 2], [2, 7], [3, 61]]) {
  let found = 0;
  for (let c = 0; c < 2 ** (2 ** n); c++) {
    const F = Array.from({ length: 2 ** n }, (_, s) => s).filter((s) => Math.floor(c / 2 ** s) % 2), all = 2 ** n - 1;
    const meet = F.includes(all) && F.every((p) => F.every((q) => F.includes(p & q)));
    const least = Array.from({ length: 2 ** n }, (_, s) => s).every((s) => { const above = F.filter((f) => (f & s) === s); return above.some((f) => above.every((g) => (f & g) === f)); });
    assert.equal(meet, least);
    found += meet;
  }
  assert.equal(found, many);
}
const least = (F, n) => Array.from({ length: 2 ** n }, (_, s) => s).filter((s) => F.some((f) => (f & s) === s)).every((s) => { const above = F.filter((f) => (f & s) === s); return above.some((f) => above.every((g) => (f & g) === f)); });
assert.deepEqual([[0, 2, 3], [1, 2, 3], [1, 2], [0, 1, 2], [0, 3]].map((F) => least(F, 2)), [true, false, false, true, true]);
assert.equal(X.minimal([0, 1], 6, X.ifthen).length, 1);
assert.equal(X.minimal([0, 1], 6, X.ifor).length, 2);

// plans
const n = 4;
for (let go = 0; go < 400; go++) {
  const want = go ? Array.from({ length: n }, () => any(X.orders(n))) : X.wants, rank = go ? Array.from({ length: n }, () => any(X.orders(n))) : X.ranks;
  const all = X.stable(want, rank), end = X.placeOf(X.settle(want, rank));
  assert.deepEqual(end, X.placeOf(X.settle(want, rank, any)));
  assert(all.some((m) => m + "" === end + ""));
  for (const m of all) {
    m.forEach((b, a) => assert(want[a].indexOf(end[a]) <= want[a].indexOf(b)));
    m.forEach((b, a) => assert(rank[b].indexOf(end.indexOf(b)) >= rank[b].indexOf(a)));
    for (const k of all) { const best = m.map((b, a) => (want[a].indexOf(b) < want[a].indexOf(k[a]) ? b : k[a])); assert.equal(new Set(best).size, n); assert(!X.blocks(best, want, rank).length); }
  }
}
{
  const likes = [[1, 2, 3], [2, 0, 3], [0, 1, 3], [0, 1, 2]];
  for (const m of [[1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]]) assert(m.some((_, a) => m.some((_, b) => a !== b && m[a] !== b && likes[a].indexOf(b) < likes[a].indexOf(m[a]) && likes[b].indexOf(a) < likes[b].indexOf(m[b]))));
}
// walks
assert.deepEqual(X.shape([1, 2, 3, 4, 2, 0, 0, 0]), { tail: 2, round: 3, missed: 3 });
{ const out = [1]; while (out.length < 7) out.push((2 * out.at(-1)) % 10); assert.deepEqual(out, [1, 2, 4, 8, 6, 2, 4]); }
// the world with i, and clocks
assert.deepEqual([5, 7, 10, 65].map((k) => X.roots(k).length), [2, 0, 2, 4]);
assert.deepEqual(X.roots(65), [8, 18, 47, 57]);
assert.equal((7 * 8) % 12, 8);
{ // two squares and Cayley's equation on the clock with 12 hours
  const m = 12;
  for (let go = 0; go < 200; go++) {
    const [a, b, c, d] = [0, 0, 0, 0].map(() => Math.floor(rnd() * m));
    assert.equal(X.mod((a * a + b * b) * (c * c + d * d) - (a * c - b * d) ** 2 - (a * d + b * c) ** 2, m), 0);
    const sq = [a * a + b * c, a * b + b * d, c * a + d * c, c * b + d * d], A = [a, b, c, d], I = [1, 0, 0, 1];
    sq.forEach((v, i) => assert.equal(X.mod(v - (a + d) * A[i] + (a * d - b * c) * I[i], m), 0));
  }
}
// pegs
assert.equal(X.holes.length, 33);
for (const [a, b, c] of X.jumps) for (const i of [0, 1]) assert.equal(X.colours(X.holes[a])[i] ^ X.colours(X.holes[b])[i], X.colours(X.holes[c])[i]);
assert.deepEqual(X.watch(X.holes.map((_, i) => i)), [0, 0]);
assert.deepEqual(X.holes.filter((h) => X.colours(h) + "" === "1,1").map(String).sort(), ["-3,0", "0,-3", "0,0", "0,3", "3,0"]);
assert.equal(new Set(Array.from({ length: 16 }, (_, m) => X.watch([[0, 0], [1, 0], [0, 1], [1, 1]].filter((_, i) => (m >> i) & 1).map(([x, y]) => X.hole(x, y))) + "")).size, 16);
{ // two neighbours give the third: the square gives the whole board
  const known = new Set([[0, 0], [1, 0], [0, 1], [1, 1]].map(([x, y]) => X.hole(x, y)));
  for (let more = true; more; ) { more = false; for (const [a, b, c] of X.jumps) if (known.has(a) && known.has(b) && !known.has(c)) known.add(c), (more = true); }
  assert.equal(known.size, 33);
}
// homophones: in the order of the list each pair silences one letter
{
  const gone = new Set();
  for (const p of X.pairs) { const [a, b] = X.says(p, gone); assert.equal((a + b).length, 1, p.join(" = ")); gone.add(a + b); }
  assert.equal(gone.size, 26);
}
// the six words, as motions of the triangle
{
  const x = [1, 0, 2], y = [0, 2, 1], word = (w) => [...w].reduce((p, c) => p.map((v) => (c === "x" ? x : y)[v]), [0, 1, 2]) + "";
  assert.equal(new Set(["", "x", "y", "xy", "yx", "xyx"].map(word)).size, 6);
  for (const w of ["xx", "yy", "xyxyxy"]) assert.equal(word(w), word(""));
}
// sand
for (let go = 0; go < 200; go++) {
  const k = 6, near = Array.from({ length: k }, () => []);
  for (let a = 0; a < k; a++) for (let b = a + 1; b < k; b++) if (b === a + 1 || rnd() < 0.3) near[a].push(b), near[b].push(a);
  const g = near.map((l) => Math.floor((rnd() * l.length * 3) / 2)), one = X.calmDown(near, g, (l) => l[0], 3000), two = X.calmDown(near, g, any, 3000);
  assert.deepEqual(one, two);
}
// fire in space
{
  const cells = Array.from({ length: 27 }, (_, i) => [Math.floor(i / 9), Math.floor(i / 3) % 3, i % 3]), burn = new Set(cells.filter((c) => (c[0] + c[1] + c[2]) % 3 === 0).map(String));
  assert.equal(burn.size, 9);
  for (let more = true; more; ) { more = false; for (const c of cells) if (!burn.has(c + "") && [0, 1, 2].flatMap((d) => [-1, 1].map((e) => c.map((v, i) => (i === d ? v + e : v)) + "")).filter((s) => burn.has(s)).length >= 3) burn.add(c + ""), (more = true); }
  assert.equal(burn.size, 27);
}
// a half
assert(!Array.from({ length: 12 }, (_, h) => (2 * h) % 12).includes(1));
{ // the solution in the piece with the pegs: legal, and the observation never changes
  let pegs = X.holes.map((_, i) => i).filter((i) => i !== X.hole(0, 0));
  for (const [a, b] of X.solution) { const next = X.move(pegs, a, b); assert(next); assert.deepEqual(X.watch(next), X.watch(pegs)); pegs = next; }
  assert.deepEqual(pegs, [X.hole(0, 0)]);
}
