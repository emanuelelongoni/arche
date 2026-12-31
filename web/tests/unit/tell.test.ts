// Every reading as an assistant gets it: no mark is left in it, and each exercise that it names can be fetched.
import { strict as assert } from "node:assert";
import { test } from "node:test";
import "../../scripts/hooks.mjs";

const { developments } = await import("../../lib/developments.ts");
const { key, open } = await import("../../lib/mcp/tell.ts");

test("no reading holds a raw mark, and every exercise that one names has a key", () => {
  const raw: string[] = [];
  const refused: string[] = [];
  for (const id of developments().keys()) {
    const text = open(id)!;
    if (/^:::?[a-z]|^\+\+\+|\[\^|!\[[^\]]*\](?!\()/m.test(text)) raw.push(id);
    for (const [, named] of text.matchAll(/call answer_key with (\S+?)\.(?=\s|\))/g)) if (!key(named)) refused.push(named);
  }
  assert.deepEqual(raw, []);
  assert.deepEqual(refused, []);
});

test("the choices of a drill that asks for a fact may stand at the top of its file", () => {
  assert.match(key("practise/eight-and-fifteen")!, /Answer: \(e\)/);
});
