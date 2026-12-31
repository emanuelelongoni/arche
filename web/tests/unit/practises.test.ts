// What a problem trains, out of all that its solution uses.
import { strict as assert } from "node:assert";
import { test } from "node:test";
import "../../scripts/hooks.mjs";

const { lessonOf, practised } = await import("../../lib/practises.ts");
const { incoming, loadAtom } = await import("../../lib/repo.ts");
const { problemsOf } = await import("../../lib/theorem.ts");

type Fact = { kind: string; cluster: string; named: boolean; uses: Map<string, string>; solves?: string };
const atom = (kind: string, uses: Record<string, string> = {}, more: Partial<Fact> = {}): Fact => ({ kind, cluster: "a", named: true, uses: new Map(Object.entries(uses)), ...more });
const facts = (atoms: Record<string, Fact>, needed: Record<string, number>) => ({ atoms: new Map(Object.entries(atoms)), needed: new Map(Object.entries(needed)) });

test("what is needed everywhere, only read, or has no name is not what a problem trains", () => {
  const got = practised(
    facts(
      {
        "x.one": atom("problem"),
        "x.one.solution": atom("solution", { rare: "apply", common: "apply", told: "read", against: "compare", bare: "apply", word: "apply" }, { solves: "x.one" }),
        rare: atom("statement"),
        common: atom("statement"),
        told: atom("statement"),
        against: atom("statement"),
        bare: atom("statement", {}, { named: false }),
        word: atom("definition"),
      },
      { rare: 4, common: 1200, told: 4, against: 4, bare: 4, word: 4 },
    ),
  );
  assert.deepEqual([...got], [["x.one", ["rare"]]]);
});

test("the lesson of a problem comes first, and there are never more than two", () => {
  const got = practised(
    facts(
      {
        "x.a.b.01": atom("problem"),
        "x.a.b.01.solution": atom("solution", { p: "apply", q: "apply", r: "apply" }, { solves: "x.a.b.01" }),
        "a.b": atom("statement"),
        p: atom("statement"),
        q: atom("statement"),
        r: atom("statement"),
      },
      { p: 3, q: 5, r: 7 },
    ),
  );
  assert.deepEqual(got.get("x.a.b.01"), ["a.b", "p"]);
});

test("the lesson is found from the name of the problem", () => {
  const has = (id: string) => ["grp.cosets.lagrange", "ring.poly.zeros"].includes(id);
  assert.equal(lessonOf("x.grp.cosets.lagrange.01", has), "grp.cosets.lagrange");
  assert.equal(lessonOf("x.ring.poly.zeros", has), "ring.poly.zeros");
  assert.equal(lessonOf("x.top.tube.miss", has), undefined);
});

test("in the library: every named entry exists and has the problem on its page", () => {
  assert.deepEqual(incoming("x.ring.poly.zeros").practises, ["ring.poly.too-many"]);
  assert.ok(problemsOf("ring.poly.too-many").some((p) => p.id === "x.ring.poly.zeros"));
  assert.ok(problemsOf("grp.cosets.lagrange").slice(0, 5).every((p) => p.id.startsWith("x.grp.cosets.lagrange.")));
  for (const p of problemsOf("grp.cosets.lagrange"))
    for (const t of incoming(p.id).practises) {
      assert.ok(loadAtom(t), t);
      assert.ok(incoming(t).problems.includes(p.id), `${p.id} on ${t}`);
    }
});
