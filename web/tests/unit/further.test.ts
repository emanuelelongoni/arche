import assert from "node:assert/strict";
import { test } from "node:test";
import { DAY, type Belief } from "../../lib/study/known.ts";
import { arrange, further, knows, type Further, type NextData, type Said } from "../../lib/study/next.ts";

const step = (id: string, from: number[], more: Partial<Further> = {}): Further => ({ id, kind: "deepen", href: `/atom/${id}`, title: id, why: "", from, needs: [], ...more });
const reading = (id: string, needs: number[]) => ({ id, slug: id, title: id, href: "", inquiry: "q", written: true, needs, tree: 0, minutes: 20, opens: 0, questions: [] });
const d = (...steps: Further[]) => ({ subjects: [{ id: "groups", title: "Groups" }], readings: [reading("a", []), reading("b", [0]), reading("c", [])], owner: {}, devs: {}, inquiries: [], background: [], further: steps }) as unknown as NextData;
const has = (...held: number[]) => ({ held }) as unknown as Belief;
const said = (more: Partial<Said> = {}): Said => ({ v: 1, from: 0.5, far: null, focus: [], scope: null, lacks: [], began: null, ended: null, says: {}, later: {}, goal: null, way: null, grounds: [], set: {}, ...more });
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

test("proofs stand in the order in which the reader can follow them", () => {
  // Reading 0 is held in 7 of 10 sets, and 1 too, but both together only in 4. Nobody has reading 2.
  const sets = Uint8Array.from([...Array(4).fill([1, 1, 0]), ...Array(3).fill([1, 0, 0]), ...Array(3).fill([0, 1, 0])].flat());
  const b = { nodes: [{}, {}, {}], sets, many: 10, held: [0.7, 0.7, 0] } as unknown as Belief;
  const order = (...needs: ([number[], number] | null)[]) => arrange(b, needs.map((n, i) => ({ id: "abcd"[i], needs: n && { on: n[0], unseen: n[1] } }))).map((p) => p.id + (p.ready ? "!" : "")).join(" ");
  assert.equal(order([[2], 0], [[0, 1], 0], [[1], 0]), "c! b a");
  // What no reading shows keeps a proof from being called ready.
  assert.equal(order([[0], 1], [[1], 0]), "b! a");
  assert.equal(order([[0, 2], 0], [[1, 2], 0]), "a b");
  // Of one proof nothing is known: only the ready ones move.
  assert.equal(order([[2], 0], null, [[0, 1], 0], [[0], 0]), "d! a b c");
});

test("a page is arranged only for somebody of whom enough is known", () => {
  const data = { subjects: [{ id: "groups", title: "Groups" }], readings: ["a", "b", "c", "e"].map((id) => reading(id, [])), owner: { a: 0, b: 1, c: 2, e: 3 }, devs: {} };
  const answer = (drill: string, at: number, by?: "next") => ({ drill, at, by, case: String(at), result: "right" as const, given: null });
  const eight = ["a", "b", "c", "e", "a", "b", "c", "e"].map((x, i) => answer(x, i + 1));
  assert.equal(knows(data, [], said()), null);
  assert.equal(knows(data, eight.slice(1), said()), null);
  assert.ok(knows(data, eight, said({ from: null })));
  // Eight answers, but about two readings.
  assert.equal(knows(data, eight.map((l, i) => ({ ...l, drill: "ab"[i % 2] })), said()), null);
  const asked = [1, 2, 3, 4, 5, 6].map((i) => answer("a", i, "next"));
  assert.ok(knows(data, asked, said({ began: 0, ended: 9 })));
  assert.equal(knows(data, asked.slice(1), said({ began: 0, ended: 9 })), null);
  assert.equal(knows(data, asked, said({ began: 0 })), null);
});

test("a beginner is offered no step, however the sets were drawn", () => {
  // 0.67 is what somebody who has not begun is given for a first reading; a count of 1200 sets can say 0.71.
  const data = d(step("x", [0]));
  assert.equal(chosen(data, has(0.71, 0, 0), said()), null);
  assert.equal(chosen(data, has(0.8, 0, 0), said()), "x");
});
