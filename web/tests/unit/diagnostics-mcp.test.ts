import "../../scripts/hooks.mjs";
import { strict as assert } from "node:assert";
import { test } from "node:test";
import { Client, InMemoryTransport } from "@modelcontextprotocol/client";
import { attach } from "../../lib/diagnostics/probe.ts";
import { observeServer } from "../../lib/diagnostics/server.ts";

const { archeServer } = await import("../../lib/mcp/server.ts");

test("MCP keeps protocol errors, cancellations and private inputs out of the aggregate", async () => {
  const canary = "CANARY-secret-query-account-exercise";
  const local = observeServer();
  const client = new Client({ name: canary, version: "0" });
  let calls = 0;
  const server = archeServer({
    async study() {
      if (++calls < 3) throw new DOMException(canary, calls === 1 ? "TimeoutError" : "AbortError");
      return canary;
    },
    async keep() { return canary; },
  });
  const [a, b] = InMemoryTransport.createLinkedPair();
  await server.connect(a);
  await client.connect(b);
  const study = () => client.callTool({ name: "my_study", arguments: {} });
  try {
    assert.equal((await client.callTool({ name: "read", arguments: { id: canary } })).isError, true);
    assert.equal((await study()).isError, true);
    assert.equal((await study()).isError, true);
    const success = await study();
    assert.deepEqual(success.content, [{ type: "text", text: canary }]);
    await client.callTool({ name: "keep_note", arguments: { title: canary, text: canary } });
    const data = local.snapshot();
    assert.ok(!JSON.stringify(data).includes(canary));
    assert.deepEqual(data.cells.filter((c) => c.outcome !== "start").map((c) => [c.operation, c.outcome, c.phase]), [
      ["read", "failed", "first"], ["my_study", "timeout", "first"], ["my_study", "cancelled", "reused"],
      ["my_study", "ok", "reused"], ["keep_note", "ok", "first"],
    ]);
    const stop = attach(() => { throw Error(canary); });
    try { assert.deepEqual(await study(), success); } finally { stop(); }
  } finally {
    local.stop();
    await client.close();
    await server.close();
  }
});
