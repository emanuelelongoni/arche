import assert from "node:assert/strict";
import { test } from "node:test";
import { DAY, type Belief } from "../../lib/study/known.ts";
import { further, hasAll, type Further, type NextData, type Said } from "../../lib/study/next.ts";

const step = (id: string, from: number[], more: Partial<Further> = {}): Further => ({ id, kind: "deepen", href: `/atom/${id}`, title: id, why: "", from, needs: [], ...more });
const reading = (id: string, needs: number[]) => ({ id, slug: id, title: id, href: "", inquiry: "q", written: true, needs, opens: 0, questions: [] });
const d = (...steps: Further[]) => ({ readings: [reading("a", []), reading("b", [0]), reading("c", [])], owner: {}, devs: {}, inquiries: [], background: [], further: steps }) as unknown as NextData;
const has = (...held: number[]) => ({ held }) as unknown as Belief;
const said = (more: Partial<Said> = {}): Said => ({ v: 1, from: 0.5, lacks: [], began: null, ended: null, says: {}, later: {}, goal: null, set: {}, ...more });
const now = Date.UTC(2026, 11, 24, 12);
const chosen = (data: NextData, b: Belief, s: Said, at = now) => further(data, b, [], s, at, "deepen")?.id ?? null;

test("a step is offered only from readings the reader has, all of them", () => {
  const data = d(step("x", [0]), step("y", [0, 1]));
  assert.equal(chosen(data, has(0.3, 0.9, 0), said()), null);
  for (let k = 0; k < 20; k++) assert.equal(chosen(data, has(0.9, 0.3, 0), said(), now + k * DAY), "x");
});

test("what the reader lacks, knows or has put off is not offered", () => {
  const data = d(step("x", [0], { needs: ["permutations"] }));
  const b = has(0.9, 0, 0);
  assert.equal(chosen(data, b, said()), "x");
  assert.equal(chosen(data, b, said({ lacks: ["permutations"] })), null);
  assert.equal(chosen(data, b, said({ says: { x: { has: true, at: 1 } } })), null);
  assert.equal(chosen(data, b, said({ later: { x: now + 1 } })), null);
  assert.equal(chosen(data, b, said({ later: { x: now - 1 } })), "x");
  assert.equal(further(data, b, [], said(), now, "expand"), null);
});

test("a step stays for the day, and over the days each has its turn", () => {
  const data = d(step("x", [0]), step("y", [0]), step("z", [2]));
  const b = has(0.9, 0, 0.9);
  assert.equal(chosen(data, b, said()), chosen(data, b, said(), now + 1000));
  assert.deepEqual([...new Set(Array.from({ length: 60 }, (_, k) => chosen(data, b, said(), now + k * DAY)))].sort(), ["x", "y", "z"]);
});

test("a reader has several readings only if they are probably held together", () => {
  // Each is held in 7 of 10 sets, but both together only in 4.
  const sets = Uint8Array.from([...Array(4).fill([1, 1]), ...Array(3).fill([1, 0]), ...Array(3).fill([0, 1])].flat());
  const b = { nodes: [{}, {}], sets, many: 10 } as unknown as Belief;
  assert.equal(hasAll(b, [0]), true);
  assert.equal(hasAll(b, [1]), true);
  assert.equal(hasAll(b, [0, 1]), false);
});
