// The larger texts on a way, on the real plan with invented texts.
import assert from "node:assert/strict";
import { test } from "node:test";
import "../../scripts/hooks.mjs";
import type { Logged } from "../../lib/study/drilled.ts";
import type { NextData, Said } from "../../lib/study/next.ts";
import type { Level, Work } from "../../lib/study/works.ts";
import { at, d as real, now, said, sure } from "./real.ts";

const { endingOf } = await import("../../lib/ending.ts");
const { onWay, today, turnOf } = await import("../../lib/study/next.ts");
const { APART, CHAPTERS, justRead, larger, chapterOf, nextChapter } = await import("../../lib/study/works.ts");
const { wayTo } = await import("../../lib/study/way.ts");

const own = (q: string) => real.readings.flatMap((r, i) => (r.inquiry === q ? [i] : []));
const text = (id: string, of: string[], needs: (string | [string, number, boolean?])[] | null, chapters = 1): Work => ({
  id,
  level: id.split(":")[0] as Level,
  href: `/${id.replace(":", "/")}`,
  title: id,
  question: "",
  chapters,
  minutes: 30,
  of: of.map(own),
  needs: needs && needs.map((n) => (typeof n === "string" ? { of: at(n), from: 0 } : { of: at(n[0]), from: n[1], ...(n[2] && { light: true }) })),
});
const having = (...works: Work[]): NextData => ({ ...real, works });
const LAWS = "group-laws/doing-and-undoing";

/** Goes on to the end; what is proposed is done. */
function play(d: NextData, s: Said, has = new Set<number>()) {
  const log: Logged[] = [];
  const out: (string | number)[] = [];
  for (let t = now; out.length < 1500; ) {
    t += 60_000;
    const b = sure((i) => has.has(i));
    const next = onWay(d, b, log, s, t);
    const w = larger(d, (i) => has.has(i), log, s, t, next);
    if (w) {
      for (const n of w.work.needs!) assert.ok(n.light || n.from > w.chapter || has.has(n.of), `${w.work.id} ${w.chapter}`);
      s.says[chapterOf(w.work, w.chapter)] = { has: true, at: t };
      out.push(chapterOf(w.work, w.chapter));
    } else if (next === null) return out;
    else {
      assert.ok(d.readings[next].needs.every((j) => has.has(j)));
      has.add(next);
      const r = d.readings[next];
      if (r.questions.length) log.push({ drill: r.questions[0].id, result: "right", given: null, at: t });
      else s.says[r.id] = { has: true, at: t };
      out.push(next);
    }
  }
  throw new Error("no end");
}

test("a long inquiry opens its readings, its chapters come in order, and the way is the same with it", () => {
  const plain = play(real, said({ goal: "subject:groups" }));
  const d = having(text("inquiry:group-laws", ["group-laws"], [], 8), text("inquiry:coset-actions", ["coset-actions"], [LAWS], 7));
  const walk = play(d, said({ goal: "subject:groups" }));
  assert.deepEqual(walk.filter((x) => typeof x === "number"), plain, "no reading more, none less, and in the same order");
  for (const [q, n] of [["group-laws", 8], ["coset-actions", 7]] as const) {
    const parts = walk.flatMap((x, k) => (typeof x === "string" && x.startsWith(`page:/inquiry/${q}/`) ? [{ x, k }] : []));
    assert.deepEqual(parts.map((p) => p.x), Array.from({ length: n }, (_, k) => `page:/inquiry/${q}/${k + 1}`));
    assert.ok(parts[0].k < walk.findIndex((x) => typeof x === "number" && real.readings[x].inquiry === q));
    // Never more than a few chapters in a row, and never long between them.
    for (let k = CHAPTERS; k < parts.length; k += CHAPTERS) assert.equal(parts[k].k - parts[k - 1].k, CHAPTERS + 1);
  }
});

test("an inquiry that is the goal: its text comes as soon as what it needs is there, long before its readings", () => {
  const d = having(text("inquiry:sylow", ["sylow"], [LAWS, "subgroups/test"], 7), text("inquiry:group-laws", ["group-laws"], [], 8));
  const walk = play(d, said({ goal: "sylow" }));
  const first = walk.indexOf("page:/inquiry/sylow/1");
  const reading = walk.findIndex((x) => typeof x === "number" && real.readings[x].inquiry === "sylow");
  assert.ok(first > 0 && first <= 8 && reading > 25, `${first} ${reading}`);
  assert.ok(!walk.some((x) => typeof x === "string" && !x.startsWith("page:/inquiry/sylow")), "nothing else holds it up");
  assert.ok([...wayTo(real, "sylow")].every((i) => walk.includes(i)));
});

test("nothing begins that cannot be followed to its end, and what only one place uses holds nothing up", () => {
  const far = "exchange/which-limit-first";
  assert.ok(!wayTo(real, "subject:groups").has(at(far)));
  const never = play(having(text("inquiry:group-laws", ["group-laws"], [[far, 5]], 8)), said({ goal: "subject:groups" }));
  assert.ok(!never.some((x) => typeof x === "string"));
  const light = play(having(text("inquiry:group-laws", ["group-laws"], [[far, 5, true]], 8)), said({ goal: "subject:groups" }));
  assert.equal(light.filter((x) => typeof x === "string").length, 8);
  // Nobody has said what it needs, so it is not proposed.
  assert.ok(!play(having(text("inquiry:group-laws", ["group-laws"], null, 8)), said({ goal: "subject:groups" })).some((x) => typeof x === "string"));
});

test("treatises stand between inquiries, after something they gather, and not one after the other", () => {
  const d = having(...["one", "two", "three"].map((x) => text(`treatise:${x}`, ["fibres", "index"], [LAWS])));
  for (const way of ["straight", "views", "ground"] as const) {
    const walk = play(d, said({ goal: "subject:groups", way }));
    const places = walk.flatMap((x, k) => (typeof x === "string" ? [k] : []));
    assert.equal(places.length, 3);
    assert.ok(["fibres", "index"].some((q) => own(q).filter((i) => real.readings[i].role === "spine").every((i) => walk.includes(i) && walk.indexOf(i) < places[0])));
    for (const k of places.slice(0, -1)) if (typeof walk[k + 1] === "number") assert.notEqual(real.readings[walk[k - 1] as number].inquiry, real.readings[walk[k + 1] as number].inquiry);
    // At the end nothing waits for a next inquiry any more.
    const last = walk.findLastIndex((x) => typeof x === "number");
    places.slice(1).forEach((k, n) => assert.ok(k > last || k - places[n] > APART[way], `${way} ${places}`));
  }
});

test("an arc waits until one has been in two subjects, and a subject page for something of its subject", () => {
  const d = having(text("arc:same", ["fibres", "adding-scaling"], []), text("subject:linear", ["adding-scaling", "elimination"], []));
  const walk = play(d, said({ goal: "subject:groups", also: ["subject:linear"] }));
  const arc = walk.indexOf("page:/arc/same");
  for (const q of ["fibres", "adding-scaling"]) assert.ok(own(q).filter((i) => real.readings[i].role === "spine").every((i) => walk.indexOf(i) < arc && walk.includes(i)), q);
  assert.ok(walk.findIndex((x) => typeof x === "number" && ["adding-scaling", "elimination"].includes(real.readings[x].inquiry)) < walk.indexOf("page:/subject/linear"));
});

test("on the page: instead of the reading on a short day, beside it on a long one; put off, and gone when all goals rest", () => {
  const d = having(text("inquiry:group-laws", ["group-laws"], [], 8));
  const b = sure(() => false);
  const s = said({ goal: "subject:groups" });
  assert.deepEqual(today(d, b, [], s, now, 30).filter((x) => x.kind === "work" || x.kind === "read").map((x) => x.kind), ["work"]);
  assert.deepEqual(today(d, b, [], s, now, 60).filter((x) => x.kind === "work" || x.kind === "read").map((x) => x.kind), ["work", "read"]);
  assert.equal(larger(d, () => false, [], { ...s, later: { "inquiry:group-laws": now + 1 } }, now, 0), null);
  assert.equal(larger(d, () => false, [], { ...s, rest: ["subject:groups"] }, now, null), null);
});

test("after the last chapter some questions say what of its readings can be left out", () => {
  const w = text("inquiry:group-laws", ["group-laws"], [], 2);
  const d = having(w);
  const s = said({ goal: "subject:groups", says: { "page:/inquiry/group-laws/1": { has: true, at: 5 } } });
  assert.equal(justRead(d, () => false, [], s), null);
  s.says["page:/inquiry/group-laws/2"] = { has: true, at: 6 };
  assert.equal(nextChapter(s, w), null);
  assert.equal(justRead(d, () => false, [], s), "inquiry:group-laws");
  assert.ok(today(d, sure(() => false), [], s, now, 30).some((x) => x.kind === "assess" && x.why === "text"));
  const drill = real.readings[own("group-laws")[0]].questions[0].id;
  assert.equal(justRead(d, () => false, [{ drill, result: "wrong", given: null, at: 9, by: "next" }], s), null);
  assert.equal(justRead(d, () => true, [], s), null);
});

test("chapters do not take a goal's turn away", () => {
  const s = said({ goal: "subject:groups", also: ["subject:logic"] });
  const b = sure(() => false);
  const before = turnOf(real, b, [], s, now);
  s.says["page:/inquiry/group-laws/1"] = { has: true, at: now - 1 };
  assert.deepEqual(turnOf(real, b, [], s, now)?.step, before?.step);
});

test("on the last stretch to an entry no larger text comes between", () => {
  const id = "grp.nilpotent.closure-properties";
  const d = { ...having(text("treatise:near", ["group-laws"], [])), endings: { [id]: endingOf(id)! } } as NextData;
  const s = said({ goal: `atom:${id}` });
  const b = sure(() => true);
  assert.ok(larger(d, () => true, [], s, now, null), "it would come otherwise");
  const items = today(d, b, [], s, now, 30);
  assert.deepEqual(items.filter((x) => x.kind === "work" || x.kind === "step").map((x) => x.kind), ["step"]);
});
