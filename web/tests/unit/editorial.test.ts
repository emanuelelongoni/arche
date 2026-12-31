// What an editor's comment may hold, and how it is handed to Claude.
import { strict as assert } from "node:assert";
import { test } from "node:test";
import "../../scripts/hooks.mjs";
import type { Comment } from "../../lib/editorial.ts";

const { handing, isPage, readComment } = await import("../../lib/editorial.ts");
const id = "3f0a1c5e-0000-4000-8000-000000000001";
const spot = { kind: "Words", quote: "so $G$ is cyclic", before: "", after: "", way: "#a > p", heading: null, address: "/read/x", within: null };

test("a comment is taken with nothing in it that does not belong there", () => {
  const got = readComment({ id, page: "/read/x", title: "T", words: "  Why? ", spot: { ...spot, more: "x" }, reader: "somebody", settled: true });
  assert.deepEqual(got, { id, page: "/read/x", title: "T", words: "Why?", spot });
  assert.equal(readComment({ id, page: "/", title: "", words: "x" })?.spot, null);
});

test("what is not a comment is refused", () => {
  const good = { id, page: "/read/x", title: "T", words: "Why?", spot };
  for (const bad of [{ id: "1" }, { page: "//elsewhere.example" }, { page: "https://x" }, { page: "/a?b" }, { words: " " }, { words: "x".repeat(10_001) }, { words: "a\0b" }, { title: 3 }, { spot: "x" }, { spot: { ...spot, quote: 3 } }, { spot: { ...spot, way: "x".repeat(2000) } }])
    assert.equal(readComment({ ...good, ...bad }), null, JSON.stringify(bad).slice(0, 60));
  assert.equal(readComment(null), null);
  assert.equal(isPage("/atom/grp.x"), true);
});

test("the hand-off says where each comment stands, page by page, and not who wrote it", () => {
  const one = (n: number, more: Partial<Comment>): Comment => ({ id: id.replace(/1$/, String(n)), page: "/read/x", title: "A reading", spot, words: "Why?", version: "0123456789abcdef", at: `2026-12-31T10:0${n}:00Z`, reply: null, settled: null, handed: null, by: "chief@example.org", mine: true, ...more });
  const text = handing([one(3, { page: "/map", title: "The map", spot: null }), one(2, { words: "Two\nlines" }), one(1, {})]);
  assert.match(text, /^## Comments from the live site\nA reading \(`\/read\/x`\):\n- `[^`]+1` on Words, "so \$G\$ is cyclic", version 0123456789ab\n {2}> Why\?\n- `[^`]+2`.*\n {2}> Two\n {2}> lines\nThe map \(`\/map`\):\n/);
  assert.doesNotMatch(text, /@/);
});
