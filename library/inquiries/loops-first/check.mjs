// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
let seed = 11;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, range = (n) => [...Array(n).keys()], int = (a, b) => a + Math.floor((b - a + 1) * rnd());
const wild = (m) => range(m).map(() => [rnd(), rnd()]);

// the area is the sum of the regions with their numbers; neighbours differ by one; the angle gives the same number
for (let k = 0; k < 12; k++) {
  const pts = wild(int(3, 9)), n = 900;
  let sum = 0;
  range(n).forEach((j) => X.level(pts, (j + 0.5) / n).forEach(([a, b, v]) => (sum += (v * (b - a)) / n)));
  close(sum, X.area(pts), 2e-3);
  for (let i = 0; i < 40; i++) {
    const a = [rnd(), rnd()], turn = pts.reduce((s, p, i) => {
      const q = pts[(i + 1) % pts.length], d = Math.atan2(q[1] - a[1], q[0] - a[0]) - Math.atan2(p[1] - a[1], p[0] - a[0]);
      return s + d - 2 * Math.PI * Math.round(d / (2 * Math.PI));
    }, 0) / (2 * Math.PI);
    close(turn, X.around(pts, a), 1e-9);
    const row = X.level(pts, a[1]).find(([l, r]) => l < a[0] && a[0] <= r);
    assert.equal(row ? row[2] : 0, X.around(pts, a));
  }
  // n rounds need n − 1 crossings
  const most = Math.max(...range(300).map(() => Math.abs(X.around(pts, [rnd(), rnd()]))));
  assert(X.crossings(pts).length >= most - 1);
}

// the flower: each of its three outer regions has its own number
{
  const three = X.labels(X.lines.flower.points).filter((l) => l.n === -1);
  assert(three.length === 3 && three.every((l) => X.around(X.lines.flower.points, l.at) === -1));
  for (const l of Object.values(X.lines)) for (const { at, n } of X.labels(l.points)) assert.equal(X.around(l.points, at), n);
}
// a stroke there and back has no turning number, and through the nails it has no word
{
  const stroke = X.fromFinger(range(61).map((i) => [0.1 + (0.8 * i) / 60, 0.52])).map((p) => p.map((v) => Math.round(v * 1e4) / 1e4));
  assert(X.unclear(stroke) < Infinity && X.turnWords(stroke, 240).includes("not clear how far"));
  assert(X.turnWords(stroke, X.unclear(stroke)).startsWith("Here the pencil turns back sharply") && X.turnWords(stroke, 180).startsWith("The arrow shows the direction here. But"));
  assert(X.noWord(stroke).startsWith("The line runs into a nail"));
  // no number stands on a line that is drawn there and back
  const paper = (p) => p.map((q) => q.map((v) => Math.round(v * 1e4) / 1e4));
  assert.deepEqual(X.labels(paper(X.fromFinger(range(24).map((i) => (i % 2 ? [0.98, 0.98] : [0.02, 0.02]))))), []);
  // close to a nail is not into it, and corners on a cut are moved first
  for (const y of [0.519, 0.521]) assert(X.noWord(paper(X.fromFinger(X.even([[0.1, 0.85], [0.1, y], [0.5, y], [0.5, 0.85]], 80)))).startsWith("The line is too close to a nail"));
  assert(X.wordWords(paper(X.fromFinger(X.even([[0.52, 0.1], [0.52, 0.45], [0.34, 0.45], [0.34, 0.1]], 80)))).startsWith("Corners on a cut are first moved a little to the left. Word:"));
  for (const l of [...Object.values(X.lines), ...Object.values(X.cords)]) assert.equal(X.unclear(l.points), Infinity);
  for (const l of Object.values(X.cords)) assert.equal(X.noWord(l.points), "");
  assert(X.noWord([[0.34, 0.2], [0.5, 0.9], [0.1, 0.9]]).startsWith("The line begins on a cut"));
}

// turning numbers of the given lines, and one of the two numbers is odd, the other one even
for (const [k, t] of Object.entries({ ring: 1, eight: 0, loop: 2, flower: -2 })) assert.equal(X.turning(X.lines[k].points) + 0, t);
const soft = () => {
  const c = range(3).map(() => [rnd() - 0.5, rnd() - 0.5, rnd() - 0.5, rnd() - 0.5].map((v) => v * 0.3));
  return range(480).map((i) => [0, 1].map((d) => 0.5 + c.reduce((s, q, k) => s + q[d] * Math.cos(((k + 1) * 2 * Math.PI * i) / 480) + q[d + 2] * Math.sin(((k + 1) * 2 * Math.PI * i) / 480), 0)));
};
const drawn = range(40).map(soft).concat(Object.values(X.lines).map((l) => l.points));
let tested = 0;
for (const pts of drawn) {
  const t = X.turned(pts);
  if (Math.max(...t.slice(1).map((v, i) => Math.abs(v - t[i]))) > 0.15) continue; // nearly a corner
  assert(Math.abs(X.turning(pts) + X.crossings(pts).length) % 2 === 1);
  tested++;
}
assert(tested > 30, `only ${tested} smooth lines`);

// ironing: a mean of the directions, with the mistake spread evenly, never stands still
{
  const n = 720, T = 2 * Math.PI;
  for (const k of [1, 2, -3]) {
    const one = (s) => T * k * s, two = (s) => T * k * s + 0.9 * Math.sin(T * 3 * s) + 0.4 * Math.cos(T * s);
    for (const t of [0, 0.3, 0.7, 1]) {
      const v = range(n).map((i) => (1 - t) * one(i / n) + t * two(i / n)).map((a) => [Math.cos(a), Math.sin(a)]), m = [0, 1].map((c) => v.reduce((s, w) => s + w[c], 0) / n);
      assert(Math.hypot(...m) < 0.9 && v.every((w) => Math.hypot(w[0] - m[0], w[1] - m[1]) > 0.05));
    }
  }
}

// a line that has shrunk to a point has no direction, from the very beginning on
{
  const paper = (p) => X.fromFinger(p).map((q) => q.map((v) => Math.round(v * 1e4) / 1e4)), point = paper(range(240).map((i) => [i % 2 ? 0.9 : 0.1, 0.52]));
  assert(X.unclear(point) === 0 && X.turnWords(point, 0).startsWith("The line has become too small") && X.still(point, 0));
  // sixteen narrow rounds: smoothing takes them off the nail, and this is said
  const rounds = range(240).map((i) => [0.2 + 0.18 * Math.cos((2 * Math.PI * i) / 15), 0.52 + 0.18 * Math.sin((2 * Math.PI * i) / 15)]);
  assert(X.word(rounds) === "a".repeat(16) && X.word(paper(rounds)) === "" && X.wordChange(rounds, paper(rounds)).includes("Smoothing has changed the short word"));
  assert.equal(X.wordChange(X.cords.one.points, X.cords.one.points), "");
}
// few points are enough for a line, and a line that has become tiny has no direction to show
{
  const six = [[0.5, 0.9], [0.1, 0.9], [0.1, 0.2], [0.9, 0.2], [0.9, 0.9], [0.5, 0.9]];
  assert(X.enough(six) && X.word(X.fromFinger(six)) === "ab" && !X.enough([[0.5, 0.5], [0.6, 0.5]]));
  const sixty = X.fromFinger(range(240).map((i) => [[0.1, 0.1], [0.9001, 0.1], [0.9001, 0.9001], [0.1, 0.9001]][i % 4]));
  assert(X.tiny(sixty) && [0, 100, 240].every((i) => X.turnWords(sixty, i).startsWith("The line has become too small")));
  for (const l of [...Object.values(X.lines), ...Object.values(X.cords)]) assert(!X.tiny(l.points));
}
// every meeting is counted by a mark
for (const a of X.pairs) for (const b of X.pairs.slice(0, -1)) for (let k = 0; k <= 20; k++) {
  const [p, q] = [X.numbers(a), X.numbers(b)];
  assert.equal(X.marks(p, q, k / 20).reduce((s, m) => s + m.n, 0), X.meetings(p, q, k / 20).length);
}
assert(X.meetings([0, 0], [3, 1], 0.6).length === 8 && X.marks([0, 0], [3, 1], 0.6).some((m) => m.n === 2));
// one piece over another: the gap is cut only when the piece between the crossings can be seen
for (let k = 0; k <= 100; k++) {
  const [y, x] = X.move("over", k / 100), two = Math.max(...x.points.map((p) => p[0])) > 35;
  assert.equal(two, X.moveWords("over", k / 100).includes("two crossings"), k);
  assert.equal(x.gap === "all", two && !X.moveWords("over", k / 100).includes("too close"));
  assert(!y.gap);
}
// the gap of the little loop lies at its crossing
for (let k = 0; k < 50; k++) {
  const [low, high] = X.move("loop", k / 100), p = 1.5 - (3 * k) / 100, y = 80 - 52 * p;
  assert(X.crossings([...low.points, ...high.points.slice(1), [300, -300], [-300, -300]]).some((c) => Math.hypot(c.at[0], c.at[1] - y) < 0.6), k);
  assert(k / 100 <= X.SEEN ? high.gap.some((q) => Math.hypot(q[0], q[1] - y) < 0.01) && high.gap[0][1] > y + 8 && high.gap.at(-1)[1] < y - 8 : high.gap === null && X.moveWords("loop", k / 100).includes("too small"));
}

// the two ways through the triangle: a line without crossings, one round on both, and two halves on the long one
{
  const pts = range(480).map((i) => X.bean(i / 480));
  assert.equal(X.crossings(pts).length, 0);
  close(X.sight([0, 0]), 0, 1e-4);
  assert(range(20001).every((i) => X.bean(i / 20000)[1] > -1e-12));
  assert(X.pairWords("short", 0.48).endsWith("turned by about 0.37 rounds.") && X.pairWords("long", 0.5).endsWith("turned by 0.5 rounds.") && X.pairWords("short", 1).endsWith("turned by 1 round."));
  for (const way of ["short", "long"]) for (let k = 0; k <= 100; k++) {
    const pair = X.pairAt(way, k / 100), a = X.sight(pair), [x, y] = X.bean(pair[0]), p = [150 + 92 * x, 235 - 92 * y], v = [Math.cos(a), -Math.sin(a)], l = 58;
    assert(p[0] + l * v[0] >= 12 && p[1] + l * v[1] >= -28 && p[1] + l * v[1] <= 268, `${way} ${k} ${l}`);
  }
  close(X.sightTurned("short", 1), 1, 1e-3);
  close(X.sightTurned("long", 1), 1, 1e-3);
  close(X.sightTurned("long", 0.5), 0.5, 1e-3);
  assert(range(200).every((i) => Math.sin(X.sight([0, (i + 0.5) / 200])) > -1e-6));
}

// coins: turning at the touching point is the way of the centre
for (const R of [1, 2, 3, 4.5]) for (const inside of R > 1 ? [false, true] : [false]) {
  const n = 4000, c = range(n + 1).map((i) => X.roll(R, i / n, inside).centre);
  close(c.slice(1).reduce((s, p, i) => s + Math.hypot(p[0] - c[i][0], p[1] - c[i][1]), 0) / (2 * Math.PI), X.roll(R, 1, inside).rounds, 1e-4);
}
close((2 * (2 / 3) * 2 * Math.PI * 2) / (2 * Math.PI), 8 / 3);

// the screen: never fewer meetings than the numbers say, and exactly so many for straight lines
for (const a of X.pairs) for (const b of X.pairs.slice(0, -1)) for (const bend of [0, 0.25, 0.6, 1]) {
  const [p, q] = [X.numbers(a), X.numbers(b)], m = X.meetings(p, q, bend).length, d = X.least(p, q);
  assert(m >= d && (m - d) % 2 === 0, `${a} | ${b} | ${bend}: ${m} and ${d}`);
  if (!bend) assert.equal(m, d);
  X.meetings(p, q, bend).forEach((t) => {
    const [x, y] = X.dark(p, bend, t), h = q[1] * (x - 0.4) - q[0] * (y - 0.37);
    close(h, Math.round(h), 2e-3);
  });
}
assert.equal(X.least([3, 1], [1, 2]), 5);

// words: the numbers of the nails, short words, and cards that carry the first card to the end
for (let k = 0; k < 60; k++) {
  const pts = wild(int(3, 12)), w = X.word(pts), count = (s, c) => [...s].filter((x) => x === c).length;
  X.nails.forEach((p, i) => {
    assert.equal(count(w, "ab"[i]) - count(w, "AB"[i]), X.around(pts, p));
    assert.equal(count(X.short(w), "ab"[i]) - count(X.short(w), "AB"[i]), X.around(pts, p));
  });
}
for (let k = 0; k < 400; k++) {
  const w = X.short(range(int(1, 14)).map(() => "aAbB"[int(0, 3)]).join("")), s = X.shuffles(w);
  for (const c of "ab") assert.deepEqual([...s[c].to].sort((x, y) => x - y), range(w.length + 1));
  assert.deepEqual(X.carry(w, 0), range(w.length + 1));
  if (w) assert(X.short(w + w) && X.short(w + w + w));
}
assert.equal(X.word(X.cords.loose.points) && X.short(X.word(X.cords.loose.points)), "");

// ropes
const { first, second, third } = X.ropes;
assert.deepEqual([first, second, third].map((r) => [X.colourings(r, 3), X.colourings(r, 5)]), [[9, 5], [3, 5], [3, 25]]);
assert.deepEqual(third.rules.map((r) => [r.over, ...[...r.under].sort()].join("")).sort(), ["012", "123", "203", "301"]);
assert(X.fits(third, [0, 1, 4, 3], 5).every(Boolean));
const mod = (a, n) => ((a % n) + n) % n;
for (const n of [3, 5]) for (const x of range(n)) for (const y of range(n)) for (const z of range(n)) {
  assert.equal(mod(2 * x - (2 * y - z), n), mod(2 * (2 * x - y) - (2 * x - z), n));
  if (n === 3) assert.equal(mod(y + z - 2 * x, 3) === 0, new Set([x, y, z]).size !== 2);
}

for (const x of range(3)) for (const y of range(3)) {
  const s = (a) => (c) => mod(2 * a - c, 3), z = mod(2 * x - y, 3);
  assert(range(3).every((c) => s(x)(s(y)(s(x)(c))) === s(z)(c)));
  assert.equal(range(3).every((c) => s(x)(s(y)(c)) === s(y)(s(x)(c))), x === y);
}

// a knot in an open rope: both ends have the same colour, and each colour comes three times
{
  const open = range(81).map((k) => range(4).map((i) => Math.floor(k / 3 ** i) % 3)).filter(([x, y, z, e]) => [x + z - 2 * y, y + z - 2 * x, e + y - 2 * z].every((v) => mod(v, 3) === 0));
  assert(open.length === 9 && open.every(([x, , , e]) => x === e) && range(3).every((c) => open.filter(([x]) => x === c).length === 3));
}

// four shuffles of up to four cards that obey the rules do nothing
{
  const all = (n) => (n ? all(n - 1).flatMap((p) => range(n).map((i) => [...p.slice(0, i), n - 1, ...p.slice(i)])) : [[]]), P = all(4), mul = (p, q) => p.map((_, i) => p[q[i]]), inv = (p) => p.map((_, i) => p.indexOf(i));
  const next = new Map(P.map((a) => [a.join(""), P.filter((b) => mul(mul(a, b), inv(a)).join("") === mul(b, b).join(""))]));
  const to = (a) => next.get(a.join(""));
  for (const a of P) for (const b of to(a)) for (const c of to(b)) for (const d of to(c)) if (to(d).some((e) => e.join("") === a.join(""))) for (const p of [a, b, c, d]) assert.equal(p.join(""), "0123");
}
console.log("loops-first: the numbers are right");
