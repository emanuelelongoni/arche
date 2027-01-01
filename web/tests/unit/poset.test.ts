import assert from "node:assert/strict";
import test from "node:test";
// @ts-expect-error plain JavaScript of the way finder
import { Way } from "../../app/way/way.js";
// @ts-expect-error plain JavaScript of the way finder
import { poset } from "../../app/way/poset.js";

/** Forty stages, each resting on some earlier ones, always the same. */
const needs = Array.from({ length: 40 }, (_, k) =>
  [
    ...new Set([k - 1 - (k % 5), k - 2 - ((k * 7) % 11), k % 9 ? -1 : k - 20]),
  ].filter((j) => j >= 0),
);
const stages = needs.map((_, k) => ({
  lines: () => 1 + (k % 3),
  leaves: k % 14,
  more: k % 2,
  done: k < 4,
  now: k === 4,
}));

test("what a stage rests on stands below it, no row is empty and none is too full", () => {
  const { lv } = Way.layout(needs, {
    w: 150,
    h: 60,
    gap: 16,
    row: 100,
    most: 5,
    thin: -16,
  });
  needs.forEach((l, k) =>
    l.forEach((j) => assert.ok(lv[j] < lv[k], `${j} below ${k}`)),
  );
  for (let y = 0; y <= Math.max(...lv); y++) {
    const n = lv.filter((v: number) => v === y).length;
    assert.ok(n >= 1 && n <= 5, `row ${y} has ${n}`);
  }
});

for (const width of [320, 390, 768, 1440])
  test(`the cards stay on a page ${width} wide and do not touch one another`, () => {
    const P = poset(stages, needs, { width });
    P.at.forEach(([x, y]: number[], i: number) => {
      assert.ok(
        x - P.wide[i] / 2 >= 0 && x + P.wide[i] / 2 <= width,
        `card ${i} at ${x}`,
      );
      P.at.forEach(([u, v]: number[], j: number) => {
        if (i < j)
          assert.ok(
            Math.abs(x - u) >= (P.wide[i] + P.wide[j]) / 2 ||
              Math.abs(y - v) >= (P.tall[i] + P.tall[j]) / 2,
            `cards ${i} and ${j}`,
          );
      });
    });
    // Every need has its line, also those that are only seen when the stage is chosen.
    const lines = [...P.svg.matchAll(/data-e="(\d+)-(\d+)"/g)]
      .map((m) => `${m[1]}-${m[2]}`)
      .sort();
    assert.deepEqual(
      lines,
      needs.flatMap((l, k) => l.map((j) => `${j}-${k}`)).sort(),
    );
    assert.ok(!P.svg.includes("NaN"));
    // No line runs behind a card that it does not leave or reach.
    for (const [, from, to, d] of P.svg.matchAll(
      /data-e="(\d+)-(\d+)"[^>]* d="([^"]+)"/g,
    ))
      for (const [, px, py] of d.matchAll(/(-?[\d.]+) (-?[\d.]+)/g))
        P.at.forEach(([x, y]: number[], i: number) => {
          const under =
            Math.abs(+px - x) < P.wide[i] / 2 &&
            Math.abs(+py - y) < P.tall[i] / 2;
          assert.ok(
            !under || i === +from || i === +to,
            `line ${from}-${to} runs behind ${i}`,
          );
        });
  });
