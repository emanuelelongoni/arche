import assert from "node:assert/strict";
import { test } from "node:test";
import { DAY, type Belief } from "../../lib/study/known.ts";
import { arrange, beliefOf, further, knows, type Further, type NextData, type Said } from "../../lib/study/next.ts";

const step = (id: string, from: number[], more: Partial<Further> = {}): Further => ({ id, kind: "deepen", href: `/atom/${id}`, title: id, why: "", from, needs: [], ...more });
const reading = (id: string, needs: number[]) => ({ id, slug: id, title: id, href: "", inquiry: "q", written: true, needs, tree: 0, minutes: 20, opens: 0, questions: [] });
const d = (...steps: Further[]) => ({ subjects: [{ id: "groups", title: "Groups" }], readings: [reading("a", []), reading("b", [0]), reading("c", [])], owner: {}, devs: {}, inquiries: [], background: [], further: steps }) as unknown as NextData;
const has = (...held: number[]) => ({ held }) as unknown as Belief;
const said = (more: Partial<Said> = {}): Said => ({ v: 1, from: 0.5, far: null, focus: [], scope: null, lacks: [], began: null, ended: null, says: {}, later: {}, goal: null, way: null, grounds: [], set: {}, ...more });
/** They say that they have these. */
const own = (...ids: string[]) => ({ says: Object.fromEntries(ids.map((id) => [id, { has: true, at: 1 }])) });
const now = Date.UTC(2026, 11, 24, 12);
const chosen = (data: NextData, b: Belief, s: Said, at = now) => further(data, b, [], s, at, "deepen")?.id ?? null;

test("a step is offered only from readings the reader has, all of them", () => {
  const data = d(step("x", [0]), step("y", [0, 1]));
  assert.equal(chosen(data, has(0.3, 0.9, 0), said(own("a", "b"))), null);
  for (let k = 0; k < 20; k++) assert.equal(chosen(data, has(0.9, 0.3, 0), said(own("a", "b")), now + k * DAY), "x");
});

test("what the reader lacks, knows or has put off is not offered", () => {
  const data = d(step("x", [0], { needs: ["permutations"] }));
  const b = has(0.9, 0, 0);
  assert.equal(chosen(data, b, said(own("a", "c"))), "x");
  assert.equal(chosen(data, b, said({ ...own("a"), lacks: ["permutations"] })), null);
  assert.equal(chosen(data, b, said({ ...own("a", "x") })), null);
  assert.equal(chosen(data, b, said({ ...own("a"), later: { x: now + 1 } })), null);
  assert.equal(chosen(data, b, said({ ...own("a"), later: { x: now - 1 } })), "x");
  assert.equal(further(data, b, [], said(own("a", "c")), now, "expand"), null);
});

test("a step stays for the day, and over the days each has its turn", () => {
  const data = d(step("x", [0]), step("y", [0]), step("z", [2]));
  const b = has(0.9, 0, 0.9);
  assert.equal(chosen(data, b, said(own("a", "c"))), chosen(data, b, said(own("a", "c")), now + 1000));
  assert.deepEqual([...new Set(Array.from({ length: 60 }, (_, k) => chosen(data, b, said(own("a", "c")), now + k * DAY)))].sort(), ["x", "y", "z"]);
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

test("a step is offered only from what the reader has given a sign of having", () => {
  const data = d(step("x", [0]));
  const log = (drill: string, result: "right" | "helped") => [{ drill, result, given: null, at: 1 }];
  const from = (l: ReturnType<typeof log>, held = 0.99) => further({ ...data, devs: { a: 0, b: 1, c: 2 } }, has(held, 0.9, 0.9), l, said({ from: 0 }), now, "deepen")?.id ?? null;
  assert.equal(from([]), null);
  // Having come some way in the subject is a sign as well.
  assert.equal(chosen(data, has(0.99, 0.9, 0.9), said({ from: 0.3 })), "x");
  assert.equal(from(log("a", "helped")), null);
  assert.equal(from(log("c", "right")), null);
  assert.equal(from(log("a", "right")), "x");
  // A good answer about what stands on it is a sign too, but no more than a sign.
  assert.equal(from(log("b", "right")), "x");
  assert.equal(from(log("b", "right"), 0.71), null);
});

test("who says that they know a reading is believed, also where they had begun nothing", () => {
  const data = d();
  for (const from of [null, 0]) {
    const before = beliefOf(data, [], said({ from }), now).held[0];
    const after = beliefOf(data, [], said({ from, ...own("a") }), now).held[0];
    assert.ok(before < 0.5 && after > 0.85, `${before} ${after}`);
  }
});
