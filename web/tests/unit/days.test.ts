import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { dateAt, FAMILIES, FIRST, latest, PLAN, plus, POSTS, shownOn } from "../../lib/days/days.ts";
import { planFor, press } from "../../lib/days/lamps.ts";
import { lampAt } from "../../lib/days/midnight.ts";
import { codeOf, pairOf } from "../../lib/days/pair.ts";
import { fold } from "../../lib/days/solid.ts";
import { BREAKS, cell, flight, project, RISE, ROUND, STEPS, TRUE_VIEW } from "../../lib/days/stairs.ts";
import { onCopy, scaleFor, TURN } from "../../lib/days/isle.ts";
import { quarrels } from "../../lib/days/clocks.ts";
import { culprit, odd, withChecks } from "../../lib/days/seven.ts";
import { cornerOf, NAMES, type Sides } from "../../lib/days/corner.ts";
import { towards } from "../../lib/days/target.ts";
import { answer, bite, full, good, left, winning } from "../../lib/days/chomp.ts";
import { alone, chance, loops, seeded, shuffled } from "../../lib/days/boxes.ts";
import { COMMA, height, miss, within } from "../../lib/days/fifths.ts";
import { both, tight, TRICK, without, type Cord } from "../../lib/days/nails.ts";
import { card, OUT } from "../../lib/days/cards.ts";

const LIBRARY = path.join(import.meta.dirname, "..", "..", "..", "library", "developments");

test("every post leads to readings that exist, under the names they have, and has its picture", () => {
  for (const id of new Set(PLAN)) {
    const p = POSTS[id];
    assert.equal(p.id, id);
    assert.ok(p.family in FAMILIES);
    assert.ok(existsSync(path.join(import.meta.dirname, "..", "..", "public", "days", `${id}.jpg`)), `picture of ${id}`);
    const of = (href: string) => readFileSync(path.join(LIBRARY, `${href.slice("/read/".length)}.md`), "utf8");
    if (p.read.href !== "#story") of(p.read.href);
    p.ways.forEach((_, n) => assert.equal(readFileSync(path.join(OUT, `${id}-${n}.svg`), "utf8"), card(p, n), `run node scripts/day-art.mjs for ${id}`));
    for (const w of p.ways) assert.equal(w.title.replaceAll("’", "'"), /^title: *"?(.*?)"?$/m.exec(of(w.href))![1].replaceAll("’", "'"), w.href);
  }
});
test("neighbouring days are of different families", () => {
  for (let i = 1; i < PLAN.length; i++) assert.notEqual(POSTS[PLAN[i]].family, POSTS[PLAN[i - 1]].family);
});
test("a day before the first shows nothing, and after the last the posts come round again and say so", () => {
  assert.equal(shownOn(plus(FIRST, -1)), null);
  for (const bad of ["2026-13-01", "2026-02-30", "tomorrow", "2027-1-1", ""]) assert.equal(shownOn(bad), null);
  assert.equal(shownOn(FIRST)!.first, null);
  const again = shownOn(plus(FIRST, PLAN.length))!;
  assert.equal(again.post.id, PLAN[0]);
  assert.equal(again.first, FIRST);
});
test("the date is that of the place", () => {
  const at = Date.parse("2026-12-31T23:30:00Z");
  assert.equal(dateAt(at, "Europe/Rome"), "2027-01-01");
  assert.equal(dateAt(at, "America/New_York"), "2026-12-31");
  assert.equal(dateAt(at, "Nowhere/None"), "2026-12-31");
  assert.equal(latest(Date.parse("2026-12-31T10:30:00Z")), "2027-01-01");
});
test("every house can be lit, from any state that presses lead to", () => {
  for (const n of [3, 4, 5, 6, 7]) {
    let s = Array<number>(n * n).fill(0);
    for (const i of [0, 4, 5, 8]) s = press(n, s, i);
    planFor(n, s)!.forEach((x, i) => x && (s = press(n, s, i)));
    assert.ok(s.every(Boolean), `${n}`);
  }
});
test("every number stands for one pair", () => {
  for (let k = 0; k < 5000; k++) assert.equal(codeOf(...pairOf(k)), k);
  assert.deepEqual(pairOf(17), [2, 3]);
  assert.equal(codeOf(...pairOf(1e12)), 1e12);
});
test("the folded cards close to twenty corners", () => {
  const corners = new Set(fold(1).flat().map((p) => p.map((v) => (Math.round(v * 1e6) / 1e6 + 0).toFixed(5)).join()));
  assert.equal(corners.size, 20);
});
test("the lamp is switched at noon, at six and at nine", () => {
  assert.deepEqual(lampAt(24, 24), { on: true, presses: 0, next: 12 });
  assert.deepEqual(lampAt(24, 12), { on: false, presses: 1, next: 6 });
  assert.deepEqual(lampAt(24, 6), { on: true, presses: 2, next: 3 });
});
test("the staircase only climbs, and its end hides its beginning exactly", () => {
  for (const from of BREAKS) {
    const steps = flight(from);
    assert.equal(steps.length, STEPS);
    for (let i = 1; i < STEPS; i++) {
      assert.ok(Math.abs(steps[i].z - steps[i - 1].z - RISE) < 1e-9);
      assert.equal(Math.abs(steps[i].x - steps[i - 1].x) + Math.abs(steps[i].y - steps[i - 1].y), 1);
    }
  }
  for (let n = 0; n < STEPS; n++) {
    const [a, b] = [cell(n), cell(n + STEPS)];
    assert.deepEqual([b.x - a.x, b.y - a.y], [ROUND, ROUND]);
    const [p, q] = [project(a.x, a.y, a.z, TRUE_VIEW), project(b.x, b.y, b.z, TRUE_VIEW)];
    assert.ok(Math.hypot(p[0] - q[0], p[1] - q[1]) < 1e-9);
  }
});
test("the turned copy of the island fits on a sheet of any shape", () => {
  for (const [W, H] of [[2560, 540], [990, 600], [390, 500], [540, 2560], [320, 320], [5120, 700]]) {
    const scale = scaleFor(W, H);
    assert.ok(scale > 0.1 && scale <= 0.42);
    assert.ok(scale * (W * Math.cos(TURN) + H * Math.abs(Math.sin(TURN))) + 8 < W);
    assert.ok(scale * (W * Math.abs(Math.sin(TURN)) + H * Math.cos(TURN)) + 8 < H);
  }
  assert.equal(scaleFor(1440, 800), 0.42);
});
test("a press near a corner of the turned copy is on it, and one beside it is not", () => {
  // The upper right corner at 1200 by 720, twenty pixels of the sheet inside both edges, and twenty outside.
  const corner = (inside: number) => {
    const [x, y] = [0.42 * (600 - inside), -0.42 * (360 - inside)];
    return onCopy(x * Math.cos(TURN) - y * Math.sin(TURN), x * Math.sin(TURN) + y * Math.cos(TURN), 1200, 720);
  };
  assert.equal(corner(20), true);
  assert.equal(corner(-20), false);
});
test("no setting of the clocks changes the sum of the disagreements", () => {
  let x = 7;
  for (let k = 0; k < 200; k++) {
    const hours = Array.from({ length: 8 }, () => ((x = (x * 75 + 74) % 65537) % 60) * 3 - 90);
    assert.equal(quarrels(hours).reduce((a, b) => a + b), 24);
  }
});

test("the three circles name whichever of the seven lamps was switched, for each of the sixteen messages", () => {
  for (let m = 0; m < 16; m++) {
    const sent = withChecks([0, 1, 2, 3].map((k) => (m >> k) & 1));
    assert.deepEqual(odd(sent), [false, false, false]);
    assert.equal(culprit(sent), null);
    for (let i = 0; i < 7; i++) assert.equal(culprit(sent.map((on, j) => (i === j ? 1 - on : on))), i);
    // Two at once, and an innocent lamp is accused, as the story says.
    for (let i = 0; i < 7; i++) for (let j = 0; j < i; j++) assert.ok(![i, j, null].includes(culprit(sent.map((on, k) => (k === i || k === j ? 1 - on : on)))));
  }
});

test("the same payments lead to any amount, and each comes once", () => {
  for (const target of [-2, -0.5, 0, 0.7, 2, 4]) {
    const { payments, total } = towards(target, 10000);
    assert.equal(new Set(payments).size, 10000);
    assert.ok(payments.every((p) => p % 2 !== 0 === p > 0));
    assert.ok(Math.abs(total - target) < 0.01, `${target}: ${total}`);
  }
});
test("cards of one kind close to five solids and no more, with corners less edges plus faces two", () => {
  const found: string[] = [];
  for (const sides of [3, 4, 5, 6] as Sides[])
    for (const many of [3, 4, 5, 6]) {
      const c = cornerOf(sides, many);
      if (c.gap <= 0) continue;
      found.push(`${c.name} ${c.corners}`);
      assert.equal(c.corners! - (c.corners! * many) / 2 + c.faces!, 2);
    }
  assert.equal(found.length, Object.keys(NAMES).length);
  assert.deepEqual(found.sort(), ["the cube 8", "the dodecahedron 20", "the icosahedron 12", "the octahedron 6", "the tetrahedron 4"]);
});
test("whoever begins can win on every bar, and the page wins from every shape that allows it", () => {
  for (let m = 1; m <= 5; m++) for (let n = m === 1 ? 2 : 1; n <= 8; n++) assert.ok(good(full(m, n)), `${m} by ${n}`);
  // The page begins, and the other player tries every bite.
  const lost = (bar: number[]): boolean => {
    if (left(bar) === 1) return false;
    const mine = bite(bar, answer(bar)!);
    return left(mine) === 1 || mine.every((length, row) => Array.from({ length }, (_, col) => col).every((col) => row + col === 0 || lost(bite(mine, { row, col }))));
  };
  assert.ok(lost(full(3, 4)));
  // What the story says: the square, two rows, three rows, 72, and the two bites on eight rows of ten.
  for (let n = 2; n < 8; n++) assert.deepEqual(winning(full(n, n)), [{ row: 1, col: 1 }]);
  for (let n = 2; n < 12; n++) assert.deepEqual(winning(full(2, n)), [{ row: 1, col: n - 1 }]);
  const rows = [4, 5, 6, 7, 8, 9, 10, 11, 12, 13].map((n) => (assert.equal(winning(full(3, n)).length, 1), winning(full(3, n))[0].row + 1));
  assert.deepEqual(rows, [2, 3, 2, 3, 2, 3, 2, 2, 3, 2]);
  assert.deepEqual(winning(full(3, 4)), [{ row: 1, col: 2 }]);
  assert.equal(winning(full(8, 10)).length, 2);
});
test("in a hundred boxes the loops decide, and the chances are those of the story", () => {
  assert.ok(Math.abs(chance(100) - 0.3118278) < 1e-6);
  assert.ok(chance(1_000_000) > 1 - Math.log(2) && chance(1_000_000) < 0.30686);
  assert.ok(Math.abs(alone(100).reduce((a, b) => a + b) - 1) < 1e-9);
  const random = seeded(1);
  let won = 0;
  for (let i = 0; i < 20000; i++) {
    const all = loops(shuffled(100, random));
    assert.equal(all.flat().length, 100);
    if (all[0].length <= 50) won++;
  }
  assert.ok(Math.abs(won / 20000 - 0.3118) < 0.015, `${won}`);
});
test("twelve fifths miss seven octaves by the comma, and the star closes when it is shared", () => {
  assert.ok(Math.abs(2 ** (COMMA / 1200) - 3 ** 12 / 2 ** 19) < 1e-12);
  assert.ok(Math.abs(height(12, 1) - 8400) < 1e-9);
  assert.ok(Math.abs(within(height(1, 1)) - 700) < 1e-9);
  let best = Infinity;
  const records = Array.from({ length: 53 }, (_, i) => i + 1).filter((n) => Math.abs(miss(n)) < best && ((best = Math.abs(miss(n))), true));
  assert.deepEqual(records, [1, 2, 5, 12, 41, 53]);
});
test("the cords hold with all nails and with none missing, and their lengths are those of the story", () => {
  const needsAll = (cord: Cord, nails: number) => tight(cord).length === cord.length && Array.from({ length: nails }, (_, n) => n).every((n) => tight(without(cord, n)).length === 0);
  let cord = TRICK;
  assert.ok(needsAll(cord, 2));
  for (let n = 3; n <= 8; n++) {
    cord = both(cord, [[n - 1, 1]]);
    assert.ok(needsAll(cord, n));
    assert.equal(cord.length, 3 * 2 ** (n - 1) - 2);
  }
  const halves = (from: number, n: number): Cord => (n === 1 ? [[from, 1]] : both(halves(from, n / 2), halves(from + n / 2, n / 2)));
  for (const n of [2, 4, 8, 128]) {
    assert.equal(halves(0, n).length, n * n);
    assert.ok(needsAll(halves(0, n), n));
  }
});
