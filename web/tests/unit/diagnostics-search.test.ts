// A broken pack, then an empty but valid one without embeddings. No catalogue or live service needed.
import "../../scripts/hooks.mjs";
import { strict as assert } from "node:assert";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { Client, InMemoryTransport } from "@modelcontextprotocol/client";
import { observeServer } from "../../lib/diagnostics/server.ts";

test("failed find, fallback and reuse are separate and do not disclose the query or error", async () => {
  const root = mkdtempSync(join(tmpdir(), "CANARY-index-"));
  const cwd = process.cwd();
  const prior = process.env.ARCHE_ROOT;
  const local = observeServer();
  try {
    process.chdir(root);
    process.env.ARCHE_ROOT = root;
    mkdirSync(".pack");
    writeFileSync(".pack/search.json", "CANARY-broken");
    const { archeServer } = await import("../../lib/mcp/server.ts");
    const server = archeServer(null);
    const client = new Client({ name: "test", version: "0" });
    const [a, b] = InMemoryTransport.createLinkedPair();
    await server.connect(a);
    await client.connect(b);
    const find = (query: string) => client.callTool({ name: "find", arguments: { query } });
    assert.equal(local.snapshot().cells.length, 0);
    assert.equal((await find("CANARY-private")).isError, true);
    writeFileSync(".pack/search.json", JSON.stringify({ docs: [], terms: [], written: [], n: 0 }));
    writeFileSync(".pack/search.bin", Buffer.alloc(4));
    assert.ok(!(await find("CANARY-search")).isError);
    assert.ok(!(await find("CANARY-reused")).isError);
    assert.ok(!(await find("x")).isError);
    await client.close();
    await server.close();
    const data = local.snapshot();
    assert.ok(!JSON.stringify(data).includes("CANARY"));
    const seen = (op: string, outcome: string) => data.cells.filter((x) => x.operation === op && x.outcome === outcome).reduce((n, c) => n + c.n, 0);
    for (const op of ["index", "search", "find"]) assert.equal(seen(op, "failed"), 1, op);
    assert.equal(seen("lookup", "start"), 3, "a broken index fails before resolving any hits");
    assert.equal(seen("index", "packed"), 1);
    assert.equal(seen("model", "fallback"), 1);
    assert.equal(seen("search", "fallback"), 2);
    assert.equal(seen("search", "skipped"), 1);
    assert.equal(seen("lookup", "empty"), 3);
    assert.equal(seen("find", "ok"), 3);
  } finally {
    local.stop();
    process.chdir(cwd);
    if (prior === undefined) delete process.env.ARCHE_ROOT;
    else process.env.ARCHE_ROOT = prior;
    rmSync(root, { recursive: true, force: true });
  }
});
