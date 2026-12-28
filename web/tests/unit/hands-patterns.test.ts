import assert from "node:assert/strict";
import test from "node:test";
import { marks, motions, name, places, send, type Choice, type Motion, type Shape } from "../../components/study/hands/grp-crystal/patterns.ts";

/** The table of grp.crystal.folding: free centres, corners, borders. */
const TABLE: Record<string, [string, string, number]> = {
  p1: ["", "", 0], p2: ["2,2,2,2", "", 0], p3: ["3,3,3", "", 0], p4: ["4,4,2", "", 0], p6: ["6,3,2", "", 0],
  pm: ["", "", 2], pg: ["", "", 0], cm: ["", "", 1],
  pmm: ["", "2,2,2,2", 1], pmg: ["2,2", "", 1], pgg: ["2,2", "", 0], cmm: ["2", "2,2", 1],
  p3m1: ["", "3,3,3", 1], p31m: ["3", "3", 1], p4m: ["", "4,4,2", 1], p4g: ["4", "2", 1], p6m: ["", "6,3,2", 1],
};
const shapes = (turns: Choice["turns"]): Shape[] => (turns < 3 ? ["rectangle", "rhombus"] : turns === 4 ? ["square"] : ["triangles"]);
const choices: Choice[] = ([1, 2, 3, 4, 6] as const).flatMap((turns) =>
  shapes(turns).flatMap((shape) =>
    (turns === 3 ? (["none", "along", "across"] as const) : (["none", "along"] as const)).flatMap((over) =>
      (over === "none" ? [[0, 0] as [number, number]] : places(turns, shape)).map((x) => ({ turns, shape, over, x })),
    ),
  ),
);

test("the choices give all seventeen kinds, each with the marks of the table", () => {
  const seen = new Set<string>();
  for (const c of choices) {
    const { all, extra } = motions(c);
    if (extra) continue;
    const [kind, m] = [name(all), marks(all)];
    seen.add(kind);
    assert.ok(TABLE[kind], `${kind} for ${JSON.stringify(c)}`);
    const down = (n: number[]) => [...n].sort((a, b) => b - a).join();
    assert.deepEqual([down(m.free), down(m.corners), m.borders], TABLE[kind], JSON.stringify(c));
  }
  assert.deepEqual([...seen].sort(), Object.keys(TABLE).sort());
});

test("there is no pattern exactly when the square of the motion that turns over is no shift of the net", () => {
  const none = choices.filter((c) => motions(c).extra).map((c) => `${c.turns} ${c.shape} ${c.over} ${c.x}`);
  assert.deepEqual(none.filter((s) => s.startsWith("2")), ["2 rhombus along 6,0", "2 rhombus along 0,6"]);
  assert.equal(none.filter((s) => s.startsWith("3 triangles across")).length, 2);
  assert.equal(none.length, 4);
});

test("the motions of each pattern form a group up to shifts", () => {
  const points: [number, number][] = [[1, 2], [5, 3], [2, 11]]; // three points tell two motions apart
  const said = (f: (p: [number, number]) => [number, number]) => {
    const [o, ...rest] = [[0, 0] as [number, number], ...points].map(f);
    return [o.map((v) => ((v % 12) + 12) % 12), ...rest.map((q) => [q[0] - o[0], q[1] - o[1]])].join(" ");
  };
  for (const c of choices) {
    const { all, extra } = motions(c);
    if (extra) continue;
    const keys = new Set(all.map((g: Motion) => said((p) => send(g, p))));
    assert.equal(keys.size, all.length);
    for (const g of all) for (const h of all) assert.ok(keys.has(said((p) => send(g, send(h, p)))));
  }
});
