// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const { lg, sum } = X;
const words = (n) => Array.from({ length: 2 ** n }, (_, i) => (n ? i.toString(2).padStart(n, "0") : ""));
const weights = (n) => {
  const w = Array.from({ length: n }, () => Math.random() + 1e-3), s = sum(w);
  return w.map((x) => x / s);
};
const binom = (n, k) => Math.round(2 ** X.lchoose(n, k));

// room
const ways = (row, list) => (row === "" ? 1 : sum(list.map((w) => (row.startsWith(w) ? ways(row.slice(w.length), list) : 0))));
assert.equal(ways("0100", ["0", "1", "00", "01"]), 4);
for (let n = 0; n <= 14; n++) for (const r of words(n)) assert(ways(r, ["0", "01", "011"]) <= 1);
for (const l of [[1, 2, 3, 3], [2, 2, 2, 3, 3], [3, 1, 3, 2], [5, 5, 2, 4, 1]]) {
  assert(X.room(l) <= 1);
  const w = X.serve(l);
  assert(X.clear(w));
  assert.deepEqual(w.map((x) => x.length), [...l].sort((a, b) => a - b));
}
close(X.room([1, 2, 2, 3]), 9 / 8);
close(X.room(["000", "010", "100", "110"].map((w) => w.length)), 1 / 2);
assert(!["0", "1"].some((v) => X.clear([v, "000", "010", "100", "110"])));

// entropy
const horses = X.races.horses.p;
close(sum(horses), 1);
close(X.entropy(horses), 2);
close(X.average(horses, [1, 2, 3, 4, 6, 6, 6, 6]), 2);
close(X.room([1, 2, 3, 4, 6, 6, 6, 6]), 1);
for (let k = 0; k < 300; k++) {
  const n = 2 + (k % 6), p = weights(n), q = weights(n), H = X.entropy(p);
  assert(X.price(p, q) > 0 && H <= lg(n) + 1e-12);
  const up = p.map((x) => Math.ceil(lg(1 / x)));
  assert(X.room(up) <= 1 && X.average(p, up) < H + 1);
  const best = X.huffman(p);
  assert(best >= H - 1e-9 && best <= X.average(p, up) + 1e-9);
}
close(X.huffman(X.races.cards.p), 1.9);
close(X.average([0.4, 0.3, 0.2, 0.1], [2, 2, 2, 2]), 2);

// Huffman against every plan, for small lists
const plans = (w) => {
  if (w.length === 1) return 0;
  let best = Infinity;
  for (let s = 1; s < 2 ** (w.length - 1); s++) best = Math.min(best, plans(w.filter((_, i) => i && (s >> (i - 1)) & 1)) + plans(w.filter((_, i) => !(i && (s >> (i - 1)) & 1))));
  return sum(w) + best;
};
for (let k = 0; k < 60; k++) {
  const p = weights(2 + (k % 5));
  close(plans(p), X.huffman(p), 1e-9);
}
close(plans([1, 1, 2, 3, 5, 8]), X.huffman([1, 1, 2, 3, 5, 8]));

// thirteen coins: no first weighing leaves at most nine cases on each side
for (let k = 0; k <= 6; k++) assert(2 * k > 9 || 2 * (13 - 2 * k) > 9);

// the bent coin
const bent = [0.9, 0.1], fair = [0.5, 0.5], H = X.entropy(bent);
close(H, 0.469, 1e-4);
const rows = (n) => words(n).map((w) => [...w].reduce((s, x) => s * bent[+x], 1));
close(X.huffman(rows(2)) / 2, 0.645);
close(X.huffman(rows(3)) / 3, 0.5327, 1e-4);
close(X.entropy(rows(5)), 5 * H);
assert(0.9 ** 1000 < 2e-46 && X.lchoose(1000, 100) > 464);
close(1000 * H, 469, 0.01);
close(1 + X.price(fair, bent), 1.737, 1e-4);
close(X.price(bent, fair), 0.531, 1e-4);

// the line
for (let n = 0; n <= 9; n++) {
  const all = words(n).map((w) => w.replace(/0/g, "h").replace(/1/g, "t")), names = all.map((r) => X.word(X.part(r)));
  close(sum(all.map((r) => X.part(r)[1])), 1);
  if (n) assert(X.clear(names));
  all.forEach((r, i) => assert(names[i].length < lg(1 / X.part(r)[1]) + 2));
}
// the step
close(X.named(1000, 460), 0.4551, 1e-3);
close(X.named(1000, 550), 0.9986, 1e-3);
close(X.named(10, 10), 1);
for (const n of [3, 6]) for (const b of [0, 1, 2, 3]) close(X.named(n, b), sum(rows(n).sort((x, y) => y - x).slice(0, 2 ** b)));

// races
close(X.entropy(X.field), 1.75);
close(sum(X.field.map((p, i) => p * lg(4 * X.field[i]))), 0.25);
close(sum(X.field.map((p) => p * lg(4 / 4))), 0);
for (let k = 0; k < 100; k++) {
  const p = weights(4), q = weights(4), r = weights(4);
  close(sum(p.map((x, i) => x * lg(q[i] / r[i]))), X.price(p, r) - X.price(p, q));
}
assert(100 * 4 ** 10 > 1e8 && 0.6 ** -20 > 27000);
close(2 ** -X.price(fair, bent), 0.6);

// a coin that nobody knows
const laplace = (n, k) => 1 / ((n + 1) * binom(n, k));
for (let m = 0; m < 20; m++) for (let k = 0; k <= m; k++) {
  close(laplace(m + 1, k + 1) / laplace(m, k), (k + 1) / (m + 2));
  close(laplace(m + 1, k) / laplace(m, k), (m - k + 1) / (m + 2));
  for (const c of [0.1, 0.37, 0.5, 0.9]) assert(c ** k * (1 - c) ** (m - k) <= (m + 1) * laplace(m, k) * (1 + 1e-9));
}
assert(lg(1001) < 10);
// the learner's rooms for all rows of n presses add up to one
for (const n of [1, 4, 9]) close(sum(words(n).map((w) => {
  const l = X.learner();
  for (const x of w) l.press(x === "0" ? "h" : "t");
  return 2 ** -l.bits();
})), 1);
const run = (row) => {
  const l = X.learner();
  for (const x of row) {
    const before = l.bits(), h = l.heads();
    l.press(x);
    close(l.bits() - before, -lg(x === "h" ? h : 1 - h), 1e-7);
  }
  return l.bits();
};
assert(run("ht".repeat(50)) < 25);
assert(run(Array.from({ length: 2000 }, () => (Math.random() < 0.5 ? "h" : "t"))) > 1980);

// boxes
for (const n of [3, 7]) for (const w of words(n)) {
  const mine = [...w].map(Number);
  assert.equal(X.add(mine) ^ X.add(mine), 0);
  for (let j = 0; j < n; j++) assert.equal(X.add(mine) ^ X.add(mine.map((x, i) => (i === j ? 1 - x : x))), j + 1);
}
// news
const joint = () => {
  const w = weights(12);
  return [0, 1, 2].map((x) => w.slice(4 * x, 4 * x + 4));
};
for (let k = 0; k < 200; k++) {
  const t = joint(), x = t.map(sum), y = [0, 1, 2, 3].map((j) => sum(t.map((r) => r[j]))), both = X.entropy(t.flat());
  const left = sum(y.map((q, j) => q * X.entropy(t.map((r) => r[j] / q))));
  close(both, X.entropy(y) + left);
  assert(left <= X.entropy(x) + 1e-12);
}
close(0.2 * X.entropy([0.5, 0.5]), 0.2);
close(lg(27), 4.755, 1e-3);

// shadows
const box = [];
for (let x = 0; x < 2; x++) for (let y = 0; y < 3; y++) for (let z = 0; z < 4; z++) box.push([x, y, z].join());
assert.deepEqual(X.shadows(box).map((s) => s.size), [6, 8, 12]);
for (let k = 0; k < 400; k++) {
  const c = box.filter(() => Math.random() < 0.6), [a, b, d] = X.shadows(c).map((s) => s.size);
  assert(c.length ** 2 <= a * b * d);
}
assert.equal(Math.floor((Math.SQRT2 / 3) * 4950 ** 1.5), 164172);
assert.equal(binom(100, 3), 161700);
// union
const h = (x) => X.entropy([x, 1 - x]), gold = (3 - Math.sqrt(5)) / 2;
for (let p = 0.001; p < 1; p += 0.001) assert.equal(h(1 - (1 - p) ** 2) > h(p), p < gold);

// the end
close(lg(3) - 1, 0.585, 1e-3);
for (let k = 1; k < 9; k++) assert(2 ** -k * (k + 2 ** k) > 1);
assert(120 > 2 ** 6);
{ // five cards in seven questions
  const orders = (n) => (n ? orders(n - 1).flatMap((o) => Array.from({ length: n }, (_, i) => [...o.slice(0, i), n, ...o.slice(i)])) : [[]]);
  for (const o of orders(5)) {
    let asked = 0;
    const less = (x, y) => (asked++, x < y);
    let [a, b, c, d, e] = o;
    if (!less(a, b)) [a, b] = [b, a];
    if (!less(c, d)) [c, d] = [d, c];
    if (!less(b, d)) [a, b, c, d] = [c, d, a, b];
    const put = (x, list) => {
      let lo = 0, hi = list.length;
      while (lo < hi) {
        const mid = (lo + hi) >> 1;
        less(x, list[mid]) ? (hi = mid) : (lo = mid + 1);
      }
      list.splice(lo, 0, x);
      return list;
    };
    const row = put(e, [a, b, d]), at = row.indexOf(d);
    const all = [...put(c, row.slice(0, at)), ...row.slice(at)];
    assert.deepEqual(all, [1, 2, 3, 4, 5]);
    assert(asked <= 7);
  }
}
{ // seven hats
  let won = 0;
  for (const w of words(7)) {
    const red = [...w].map(Number), said = red.map((mine, i) => {
      const others = X.add(red.map((x, j) => (j === i ? 0 : x)));
      return others === 0 ? 1 : others === i + 1 ? 0 : null;
    });
    const right = said.filter((x, i) => x === red[i]).length, wrong = said.filter((x, i) => x !== null && x !== red[i]).length;
    if (right && !wrong) won++;
    assert(right ? right === 1 && !wrong : wrong === 7);
  }
  assert.equal(won, 112);
}
for (let n = 2; n < 60; n++) for (let k = 1; k <= n / 2; k++) assert(sum(Array.from({ length: k + 1 }, (_, i) => binom(n, i))) <= 2 ** (n * h(k / n)) * (1 + 1e-9));
