import assert from "node:assert/strict";
import test from "node:test";
import { crest, crossings, drawn, places, zeros } from "../../components/study/hands/top-drawings/wave.ts";

test("the wave that dies out: crests, crossings and places agree with a search along the wave", () => {
  for (let k = 1; k < 12; k++) {
    const { u, h } = crest(k);
    assert.ok(Math.abs(Math.tan(u) - 1 / (2 * u)) < 1e-6 && u > k * Math.PI && u < (k + 1) * Math.PI);
    assert.ok(h > crest(k + 1).h);
    // No point between two zeros is drawn higher.
    for (let i = 1; i < 400; i++) assert.ok(Math.abs(drawn(1 / (k * Math.PI + (i * Math.PI) / 400))) <= h + 1e-12);
  }
  for (const h of [0.03, 0.05, 0.08, 0.1, 0.2, 0.34, 0.4]) {
    // Changes of sign of the wave minus the line, on both sides, in steps of u that no crest escapes.
    let n = 0;
    for (const side of [-1, 1]) {
      let last = drawn(side) - h;
      for (let u = 1; u < 60; u += 0.0005) {
        const now = drawn(side / u) - h;
        if (now * last < 0) n++;
        if (now) last = now;
      }
    }
    assert.equal(crossings(h), n, `${h}`);
    assert.equal(crossings(-h), n);
    for (const s of [h, -h]) {
      const at = places(s);
      assert.equal(at.length, n);
      // The wave is steep where it leaves the axis, so the place is tested and not the height.
      for (const x of at) assert.ok((drawn(x - 1e-6) - s) * (drawn(x + 1e-6) - s) < 0);
      assert.equal(new Set(at.map((x) => x.toFixed(9))).size, n);
    }
  }
  assert.equal(zeros(0.1), 43);
});
