import assert from "node:assert/strict";
import { test } from "node:test";
import { finish, odd, possible, shared, those, verdict } from "../../components/study/hands/lin-spaces/game-rules.ts";

/** All sums of some of the switches, with the switches that were used. */
const sums = (switches: number[]) => Array.from({ length: 1 << switches.length }, (_, way) => ({ way, state: switches.reduce((s, v, k) => ((way >> k) & 1 ? s ^ v : s), 0) }));

test("the game: every careful game with up to four lamps has the same length, and ends in two halves that one set of lamps explains", () => {
  const play = (n: number, board: number[]) => {
    const all = sums(board);
    const ways = possible(board);
    assert.deepEqual([...ways.keys()].sort((a, b) => a - b), [...new Set(all.map((s) => s.state))].sort((a, b) => a - b));
    for (const [state, way] of ways) assert.equal(all[way].state, state);
    for (let v = 0; v < 1 << n; v++) {
      const after = new Set(sums([...board, v]).map((s) => s.state));
      assert.equal(verdict(board, v), after.size === ways.size ? "useless" : after.has(1) ? "loses" : "safe");
    }
    const safe = those(n, board, "safe");
    if (safe.length) return safe.forEach((v) => play(n, [...board, v]));
    assert.equal(board.length, n - 1);
    const marks = Array.from({ length: (1 << n) - 1 }, (_, m) => m + 1).filter((m) => !odd(board, m).length);
    assert.equal(marks.length, 1);
    assert.equal(marks[0] & 1, 1);
    for (let x = 0; x < 1 << n; x++) assert.equal(ways.has(x), shared(x, marks[0]) % 2 === 0);
  };
  for (const n of [1, 2, 3, 4]) play(n, []);
  assert.equal(finish(5, []).length, 4);
});
