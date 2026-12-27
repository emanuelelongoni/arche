// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import fs from "node:fs";
import * as X from "./math.js";
const text = fs.readFileSync(new URL("./text.md", import.meta.url), "utf8");
const says = (s) => assert(text.includes(s), `the text no longer says: ${s}`);

// the digit at the crossing
const fits = (a, b) => Array.from({ length: 10 }, (_, x) => x).filter((x) => (a * x + b) % 10 === x);
assert.deepEqual(fits(2, 3), [7]);
for (let x = 0; x < 10; x++) assert.notEqual(9 - x, x);
for (let a = 0; a < 10; a++)
  for (let b = 0; b < 10; b++) {
    const f = fits(a, b);
    if ([0, 2, 4, 8].includes(a)) assert.equal(f.length, 1);
    else if (a === 1) assert.equal(f.length, b ? 0 : 10);
    else if (a === 6) assert.equal(f.length > 0, b === 0 || b === 5);
    else assert.equal(f.length > 0, b % 2 === 0);
    if (![0, 2, 4, 8].includes(a)) assert.notEqual(f.length, 1);
    for (const s of f) assert.equal(X.agrees(Array(5).fill(Array(5).fill(s)), X.changed(Array(5).fill(Array(5).fill(s)), (x) => (a * x + b) % 10)), 0);
  }
for (const [k, j] of Object.entries(X.change))
  for (let t = 0; t < 3000; t++) {
    const T = Array.from({ length: 5 }, () => Array.from({ length: 5 }, () => Math.floor(Math.random() * 10)));
    // put the changed diagonal in as a row, as a reader would
    const r = t % 5;
    T[r] = X.changed(T, j);
    const at = X.agrees(T, X.changed(T, j));
    if (at >= 0) assert.equal(j(T[at][at]), T[at][at]);
    if (k === "9-x" || k === "x+1") assert.equal(at, -1);
    if (k === "2x+3" && at >= 0) assert.equal(T[at][at], 7);
  }

// endless rows
const it = X.fractions();
assert.equal(Array.from({ length: 10 }, () => it.next().value.join("/")).join(), "1/2,1/3,2/3,1/4,3/4,1/5,2/5,3/5,4/5,1/6");
for (let list of Object.values(X.lists))
  for (let n = 0; n < 5; n++) {
    const d = X.missing(list);
    for (let i = 0; i < 60; i++) assert.notEqual(d(i), list(i, i));
    list = X.onTop(d, list);
    assert.equal(list(0, 7), d(7));
  }

// the staircase
{
  const f = [(n) => n * n, (n) => 2 ** n, (n) => n ** n, (n) => 100 * n];
  const F = (k, n) => f[(k - 1) % 4](n) + k, g = (n) => Math.max(...Array.from({ length: n }, (_, i) => F(i + 1, n))) + 1;
  for (let k = 1; k < 12; k++) for (let n = k; n < 14; n++) assert(g(n) > F(k, n));
}

// the eight programs
const table = X.programs.map((p, e) => Array.from({ length: 8 }, (_, n) => X.run(e, n, 1e6)));
X.programs.forEach((p, e) => table[e].forEach((c, n) => assert.equal(!c, !!(p.unknown || p.never?.(n)), `program ${e} on ${n}`)));
assert.deepEqual(table.map((r, e) => r[e]?.answer ?? null), [0, null, 1, 5, 2, 4, null, 327]);
assert.equal(table[4][5], null);
assert.equal(table[1][5], null);

// programs that print themselves
for (const [p, i] of [['twice "twice"', 0], ['loud twice "loud twice"', 1], ['backwards twice "backwards twice"', 2], ['count twice "count twice"', 3]]) {
  assert.equal(X.print(p).out, X.aims[i][1](p));
  says(p);
}
assert.equal(X.print('count twice "count twice"').out, "25");
for (const j of Object.keys(X.commands)) assert.equal(X.print(`${j} twice "${j} twice"`).out, X.commands[j](`${j} twice "${j} twice"`));
assert.equal(X.print('twice "loud"').out, 'loud "loud"');
for (const b of ["loud", "count twice", "backwards loud"]) {
  assert.equal(X.commands.twice(b), `${b} "${b}"`);
  for (const j of Object.keys(X.commands)) assert.equal(X.print(`${j} twice "${b}"`).out, X.commands[j](`${b} "${b}"`));
}

// the printer: no choice prints exactly the true sentences, and the fifth and the last behave as the text says
{
  const S = X.sentences, me = S[5];
  assert.equal(X.about(me).text, me);
  assert.equal(X.about(S[7]).text, me);
  let least = 9;
  for (let m = 0; m < 256; m++) {
    const on = new Set(S.filter((_, i) => (m >> i) & 1));
    const wrong = S.filter((s) => X.isTrue(s, on) !== on.has(s));
    assert(wrong.includes(me));
    least = Math.min(least, wrong.length);
  }
  assert.equal(least, 1);
}

// two players
const end = (a, b) => X.meet(a, b, 40).map((x) => x.at(-1));
for (const [a, b, x, y] of [["Fair", "Fair", 1, 1], ["Lenient", "Lenient", 0, 0], ["Fair", "Lenient", 0, 1], ["Fair", "Kind", 1, 1], ["Fair", "Hard", 0, 0], ["Lenient", "Kind", 1, 1], ["Lenient", "Hard", 0, 0], ["Kind", "Hard", 1, 0]]) {
  assert.deepEqual(end(a, b), [!!x, !!y], `${a} and ${b}`);
  const w = X.meet(a, b, 40);
  for (const s of w) assert(s.slice(3).every((v) => v === s[3]));
}

// machines with a tape
for (const [n, s] of [[2, 6], [3, 21], [4, 107]]) assert.deepEqual([X.work(X.parseMachine(X.known[n]), 1e5).steps, X.work(X.parseMachine(X.known[n]), 1e5).stopped], [s, true]);
assert.equal(X.work(X.parseMachine(X.known[5]), 1e6).stopped, false);
assert.equal(X.work(X.parseMachine(X.known[6]), 1e6).stopped, false);
{
  // every machine with one state, and with two: none that stops makes more than 1 and 6 steps, as far as 200 steps show
  const cell = (n) => [0, 1].flatMap((w) => ["L", "R"].flatMap((m) => ["Z", "A", "B"].slice(0, n + 1).map((q) => w + m + q)));
  let best = [0, 0];
  for (const a of cell(1)) for (const b of cell(1)) { const r = X.work(X.parseMachine(a + b), 200); if (r.stopped) best[0] = Math.max(best[0], r.steps); }
  for (const a of cell(2)) for (const b of cell(2)) for (const c of cell(2)) for (const d of cell(2)) { const r = X.work(X.parseMachine(`${a}${b}_${c}${d}`), 200); if (r.stopped) best[1] = Math.max(best[1], r.steps); }
  assert.deepEqual(best, [1, 6]);
}
// Antihydra
let h = 8;
const walk = [h], odd = [0, 1];
for (let i = 0; i < 8; i++) walk.push((h = Math.floor((3 * h) / 2)));
says(walk.join(" \\to "));

// decimals: the second false argument gives 0.4999…
const wrong = (x) => (x === 5 ? 4 : x === 9 ? 8 : 9);
assert.deepEqual([5, 0, 1, 2].map(wrong), [4, 9, 9, 9]);
for (let x = 0; x < 10; x++) assert.notEqual(wrong(x), x);
// problems: the two sets of Hypergame, and rock, paper, scissors
{
  const S = { 1: [2], 2: [1] };
  assert.deepEqual([1, 2].filter((b) => !S[b].includes(b)), [1, 2]);
  const safe = (S, n) => { let E = new Set(); for (let k = 0; k <= n; k++) for (let a = 1; a <= n; a++) if (S[a].every((b) => E.has(b))) E.add(a); return E; };
  assert.equal(safe(S, 2).size, 0);
  for (let m = 0; m < 2 ** 9; m++) {
    const T = { 1: [], 2: [], 3: [] };
    for (let i = 0; i < 9; i++) if ((m >> i) & 1) T[1 + Math.floor(i / 3)].push(1 + (i % 3));
    const E = [...safe(T, 3)].sort().join();
    for (const a of [1, 2, 3]) assert.notEqual(T[a].join(), E);
    for (const a of safe(T, 3)) assert(!T[a].includes(a));
  }
}
for (const s of [2, 3]) for (let n = 1; n < 9; n++) assert(Array.from({ length: n }, (_, k) => s ** k).reduce((a, b) => a + b, 0) < s ** n);
