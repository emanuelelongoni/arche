import { strict as assert } from "node:assert";
import { test } from "node:test";
import { aggregate } from "../../lib/diagnostics/aggregate.ts";

test("local results contain only closed dimensions and counts, even at the untyped boundary", () => {
  const local = aggregate("test");
  const secret = "CANARY-reader-note-query-token";
  const point = { route: "reading", operation: "save", outcome: "ok", ms: 73, size: 23, device: "small", network: "slow" } as const;
  local.add({ ...point, ...{ secret } });
  local.add(point);
  for (const field of ["route", "operation", "outcome", "device", "network"]) {
    local.add({ ...point, [field]: secret });
    local.add({ ...point, [field]: { toString() { throw Error(secret); } } });
  }
  assert.deepEqual(local.snapshot().cells, [
    { build: "test", route: "reading", operation: "save", outcome: "ok", phase: "none", duration: "<=100ms", size: "<=50", device: "small", network: "slow", n: 2 },
  ]);
  assert.ok(!JSON.stringify(local.snapshot()).includes(secret));
});

test("a full aggregate stays bounded, counts overflow and keeps existing cells usable", () => {
  const local = aggregate("test");
  const point = { route: "mcp", operation: "find", outcome: "ok", ms: 1 } as const;
  local.add(point);
  for (const operation of ["save", "pending", "ack", "sync"] as const) {
    for (const size of [0, 1, 3, 10, 30, 70, 120, 400]) {
      for (const ms of [1, 30, 75, 120, 420, 700, 2000, 3000, 7000, 23000])
        local.add({ route: "other", operation, outcome: "ok", ms, size });
    }
  }
  const first = local.snapshot();
  assert.equal(first.cells.length, 256);
  assert.equal(first.dropped, 65);
  first.cells[0].n = 0;
  local.add(point);
  assert.equal(local.snapshot().cells[0].n, 2);
});

import { attach, begin, count, failure } from "../../lib/diagnostics/probe.ts";

test("disabled probes do no timing and diagnostic failures do not propagate", () => {
  assert.equal(begin("save"), undefined);
  const stop = attach(() => { throw Error("CANARY"); });
  try {
    count("save", "ok");
    const complete = begin("save");
    assert.ok(complete);
    complete("failed");
    complete("ok");
    assert.equal(failure(new DOMException("CANARY", "AbortError")), "cancelled");
    assert.equal(failure(new DOMException("CANARY", "TimeoutError")), "timeout");
    assert.equal(failure({ get name() { throw Error("CANARY"); } }), "failed");
  } finally { stop(); }
  assert.equal(begin("save"), undefined);
});

test("each started task can close once and cannot spill into a later session", async () => {
  const calls: string[] = [];
  const stop = attach((_, outcome) => { calls.push(outcome); });
  const first = begin("save")!;
  const late = begin("progress")!;
  first("ok");
  first("failed");
  stop();
  const close = attach(async () => { throw Error("this rejection must be handled"); });
  late("ok");
  count("progress", "failed");
  close();
  assert.deepEqual(calls, ["start", "start", "ok"]);
});
