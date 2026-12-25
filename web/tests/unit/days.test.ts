import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { dateAt, FAMILIES, FIRST, latest, PLAN, plus, POSTS, shownOn } from "../../lib/days/days.ts";
import { planFor, press } from "../../lib/days/lamps.ts";
import { lampAt } from "../../lib/days/midnight.ts";
import { codeOf, pairOf } from "../../lib/days/pair.ts";
import { fold } from "../../lib/days/solid.ts";

const LIBRARY = path.join(import.meta.dirname, "..", "..", "..", "library", "developments");

test("every post leads to readings that exist, under the names they have, and has its picture", () => {
  for (const id of new Set(PLAN)) {
    const p = POSTS[id];
    assert.equal(p.id, id);
    assert.ok(p.family in FAMILIES);
    assert.ok(existsSync(path.join(import.meta.dirname, "..", "..", "public", "days", `${id}.jpg`)), `picture of ${id}`);
    const of = (href: string) => readFileSync(path.join(LIBRARY, `${href.slice("/read/".length)}.md`), "utf8");
    of(p.read.href);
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
