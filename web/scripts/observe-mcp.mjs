// One synthetic MCP process, with no account, notebook, network or agent. Repeat in fresh processes.
import { strict as assert } from "node:assert";
import { Client, StreamableHTTPClientTransport } from "@modelcontextprotocol/client";
import { StdioClientTransport } from "@modelcontextprotocol/client/stdio";
import { Socket } from "node:net";
import { createInterface } from "node:readline";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";

const { values: { off, packed, built } } = parseArgs({ options: {
  off: { type: "boolean", default: false }, packed: { type: "boolean", default: false }, built: { type: "boolean", default: false },
} });
process.env.ORT_DISABLE_TELEMETRY = "1";
delete process.env.CONNECTOR_ADDRESS;
if (built) process.env.NODE_ENV = "production";
if (packed) process.env.ARCHE_ROOT = fileURLToPath(new URL("../.pack", import.meta.url));
else delete process.env.ARCHE_ROOT;
let external = 0;
globalThis.fetch = Socket.prototype.connect = () => { external++; throw Error("No outbound requests"); };

const local = built && !off ? (await import("../lib/diagnostics/server.ts")).observeServer() : null;
const start = performance.now();
const client = new Client({ name: "local", version: "0" });
let child;
if (built) {
  // Invoke the built route with the SDK's HTTP envelopes in memory. No socket, proxy or hosting latency.
  const { routeModule } = (await import("../.next/server/app/mcp/route.js")).default;
  const fetch = (input, init) => {
    const request = new Request(input, init);
    return routeModule.userland[request.method](request);
  };
  await client.connect(new StreamableHTTPClientTransport(new URL("http://localhost/mcp"), { fetch }));
} else {
  const transport = new StdioClientTransport({
    command: process.execPath, args: ["--import", "./scripts/observe-stdio.mjs", "scripts/mcp.mjs"], stderr: "pipe",
    env: { ARCHE_STDIO_LAB: off ? "off" : "local", ORT_DISABLE_TELEMETRY: "1", ...(packed && { ARCHE_ROOT: process.env.ARCHE_ROOT }) },
  });
  const lines = createInterface({ input: transport.stderr });
  lines.on("line", (line) => { if (line.startsWith("lab ")) child = JSON.parse(line.slice(4)); });
  await client.connect(transport);
}
const connect = performance.now() - start;
const find = async (query) => {
  const at = performance.now();
  const result = await client.callTool({ name: "find", arguments: { query, most: 5 } }, undefined, { timeout: 120_000 });
  const ms = performance.now() - at;
  assert.ok(!result.isError && result.content[0].text, "Synthetic lookup failed");
  if (query === "Lagrange theorem") assert.ok(result.content[0].text.includes("grp.cosets.lagrange"));
  return ms;
};
// Use the same mix as the earlier six-process trial, without printing arguments or answers.
const queries = ["Lagrange theorem", "count orbits", "continuous function", "grp.cosets.lagrange"];
let first;
const warm = [];
try {
  first = await find(queries[0]);
  for (let i = 0; i < 3; i++) for (const q of queries) warm.push(await find(q));
  const read = (id) => client.callTool({ name: "read", arguments: { id } });
  for (let i = 0; i < 2; i++) assert.ok(!(await read("grp.cosets.lagrange")).isError);
  assert.equal((await read("absent-synthetic-reading")).isError, true);
} finally { await client.close(); }
assert.equal(external, 0);
if (!built) assert.equal(child?.external, 0, "Missing stdio results or unexpected outbound attempt");
const diagnostics = built ? local?.snapshot() : child.diagnostics;
assert.equal(!!diagnostics, !off);
if (diagnostics) {
  const has = (op, outcome, phase) => diagnostics.cells.some((c) => c.operation === op && c.outcome === outcome && c.phase === phase);
  assert.ok(has("find", "ok", "first") && has("find", "ok", "reused") && has("read", "failed", "reused"));
  assert.ok(has("lookup", "ok", "first") && has("lookup", "ok", "reused"));
  if (built) assert.ok(has("request", "ok", "first") && has("request", "ok", "reused"));
  assert.ok(!JSON.stringify(diagnostics).includes("lagrange"));
}
warm.sort((a, b) => a - b);
console.log(JSON.stringify({ mode: off ? "off" : "local", packed, built, connect, first, warmMedian: (warm[5] + warm[6]) / 2, external, diagnostics }));
