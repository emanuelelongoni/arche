// What the connector tells about a reader's study.
import { strict as assert } from "node:assert";
import { test } from "node:test";
import "../../scripts/hooks.mjs";
import type { Paper } from "../../lib/study/store.ts";

const { told } = await import("../../lib/mcp/study.ts");
const at = Date.UTC(2026, 11, 20);
const paper = (id: string, title: string, rest: Partial<Paper>): Paper => ({ v: 1, id, title, strokes: [], things: [], made: at, changed: at, ...rest });

test("says what a plan needs: lengths, days, the aim and what reviews said", () => {
  const DAY = 864e5;
  const now = Date.UTC(2026, 11, 28, 12);
  const drill = "grp.cosets.lagrange/below-six";
  const answers = [30, 1].map((ago, i) => ({ id: `a${i}`, at: "", x: 0, y: 0, type: "object" as const, name: "answer", state: { drill, result: "right", given: null, at: now - ago * DAY } }));
  const goal = { id: "goal", at: "", x: 0, y: 0, type: "object" as const, name: "field", state: { value: "read:nearness/how-gaps-are-filled", at: now } };
  const text = told([paper("done:said", "", { things: [goal] }), paper("done:log-2026-12", "Exercises", { things: answers })], now, [
    { exercise: drill, asked: now - DAY, outcome: "gap", remarks: [{ kind: "gap", quote: "so it is cyclic", text: "Why?" }] },
    { exercise: "grp.other/one", asked: now, outcome: "none", remarks: [] },
  ]);
  assert.match(text, /last answered an exercise at 2026-12-27T12:00 UTC\. It is now 2026-12-28T12:00 UTC/);
  assert.match(text, / \(about \d+ minutes\) https:/);
  assert.match(text, /Their aim is “Can what is missing be added\?”\. They seem to have \d+ of the \d+ readings on the way, and the others take about \d+ minutes/);
  assert.match(text, /below-six, 2026-12-27: something is missing\n {2}- gap, at “so it is cyclic”: Why\?/);
  assert.doesNotMatch(text, /grp\.other\/one/);
  assert.doesNotMatch(told([], now), /last answered|reviews/);
});

test("names what is left of the way to an entry of the library", async () => {
  const { endingOf } = await import("../../lib/ending.ts");
  const { atomTexts, home } = await import("../../lib/repo.ts");
  const now = Date.UTC(2026, 11, 28, 12);
  const id = [...atomTexts()].map(([x]) => x).find((x) => home(x) === x && endingOf(x)!.on.length && endingOf(x)!.last.length)!;
  const thing = (name: string, value: unknown) => ({ id: name, at: "", x: 0, y: 0, type: "object" as const, name: "field", state: { value, at: now } });
  const text = told([paper("done:said", "", { things: [thing("goal", `atom:${id}`), thing("began", now)] })], now);
  assert.ok(text.includes(`Their aim is “${endingOf(id)!.plain}”`));
  assert.match(text, /After these readings entries of the library are left, about \d+ minutes, in order:\n- /);
});

test("the reader's own comments and highlights are not told", () => {
  const now = Date.UTC(2026, 11, 28, 12);
  const anchor = { kind: "Words", quote: "a marked passage", before: "", after: "", way: "body", heading: null };
  const mark = (id: string, more: object) => ({ id, at: "", quote: "beside this", x: 0, y: 0, type: "mark", ink: "canopy", source: "a private word", hand: null, ...more }) as Paper["things"][number];
  const note = { id: "n", at: "", x: 0, y: 0, type: "text", source: "a note", hand: null } as Paper["things"][number];
  const text = told([paper("page:/a", "A page", { things: [mark("m1", { anchor }), mark("m2", {}), note] })], now);
  assert.match(text, /a note/);
  assert.doesNotMatch(text, /private word|marked passage|beside this/);
  // A page with nothing else on it is not named either.
  const drawn = { id: "s", at: "", tool: "marker", ink: "canopy", size: 2, pts: [[0, 0, 0.5], [9, 0, 0.5]] } as Paper["strokes"][number];
  assert.doesNotMatch(told([paper("page:/c", "Only highlighted", { strokes: [drawn] })], now), /Only highlighted|handwriting/);
  assert.doesNotMatch(told([paper("page:/b", "Only marked", { things: [mark("m3", { anchor })] })], now), /Only marked/);
});
