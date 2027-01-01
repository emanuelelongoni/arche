import { strict as assert } from "node:assert";
import { test } from "node:test";
import { aggregate, operations, type Operation, type Route } from "../../lib/diagnostics/aggregate.ts";
import { attach, begin, count, failure } from "../../lib/diagnostics/probe.ts";
import { observeServer } from "../../lib/diagnostics/server.ts";

test("local results contain only closed dimensions and counts, even at the untyped boundary", () => {
  const local = aggregate("test");
  const secret = "CANARY-reader-note-query-token";
  const point = { route: "reading", operation: "save", outcome: "ok", ms: 73, size: 23, device: "small", network: "slow" } as const;
  local.add({ ...point, ...{ secret } });
  local.add(point);
  for (const field of ["route", "operation", "outcome", "device", "network", "phase"]) {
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
  const stop = attach(({ outcome }) => { calls.push(outcome); });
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

test("untyped operations cannot extend process tracking or pollute a later valid sample", () => {
  const local = observeServer();
  try {
    for (let i = 0; i < 10_000; i++) begin(("CANARY-" + i) as Operation)?.("ok");
    assert.deepEqual(local.snapshot(), { cells: [], dropped: 0 });
    begin("find")?.("ok");
    begin("find")?.("failed");
    assert.deepEqual(local.snapshot().cells.map((c) => c.phase), ["first", "first", "reused", "reused"]);
    const first = new Set(operations);
    const stop = attach(() => {}, { first });
    try {
      begin("CANARY-secret" as Operation)?.("failed");
      assert.deepEqual([...first], [...operations]);
      begin("read")?.("ok");
      assert.equal(first.size, operations.length - 1);
    } finally { stop(); }
  } finally { local.stop(); }
});

test("a task still belongs to the view where it began after a soft navigation", () => {
  let at: Route = "reading";
  const routes: (Route | undefined)[] = [];
  const stop = attach(({ route }) => { routes.push(route); }, { route: () => at });
  try {
    const end = begin("save")!;
    at = "next";
    end("ok");
    assert.deepEqual(routes, ["reading", "reading"]);
  } finally { stop(); }
});
