// One synthetic MCP process, with no account, notebook, network or agent. Repeat in fresh processes.
import "./hooks.mjs";
import { strict as assert } from "node:assert";
import { InMemoryTransport, Client, StreamableHTTPClientTransport } from "@modelcontextprotocol/client";
import { Socket } from "node:net";
import { parseArgs } from "node:util";

const { values: { off, packed, built } } = parseArgs({ options: {
  off: { type: "boolean", default: false }, packed: { type: "boolean", default: false }, built: { type: "boolean", default: false },
} });
process.env.ORT_DISABLE_TELEMETRY = "1";
delete process.env.CONNECTOR_ADDRESS;
if (built) process.env.NODE_ENV = "production";
if (packed) process.env.ARCHE_ROOT = new URL("../.pack", import.meta.url).pathname;
else delete process.env.ARCHE_ROOT;
let external = 0;
globalThis.fetch = Socket.prototype.connect = () => { external++; throw Error("No outbound requests"); };
const local = off ? null : (await import("../lib/diagnostics/server.ts")).observeServer();
const start = performance.now();
const client = new Client({ name: "local", version: "0" });
let server;
if (built) {
  // Invoke the built route with the SDK's HTTP envelopes in memory. No socket, proxy or hosting latency.
  const { routeModule } = (await import("../.next/server/app/mcp/route.js")).default;
  const fetch = (input, init) => {
    const request = new Request(input, init);
    return routeModule.userland[request.method](request);
  };
  await client.connect(new StreamableHTTPClientTransport(new URL("http://localhost/mcp"), { fetch }));
} else {
  const { archeServer } = await import("../lib/mcp/server.ts");
  server = archeServer(null);
  const [a, b] = InMemoryTransport.createLinkedPair();
  await server.connect(a);
  await client.connect(b);
}
const connect = performance.now() - start;
const find = async () => {
  const at = performance.now();
  const result = await client.callTool({ name: "find", arguments: { query: "Lagrange's theorem", most: 5 } });
  const ms = performance.now() - at;
  assert.ok(!result.isError && result.content[0].text.includes("grp.cosets.lagrange"), "Synthetic lookup failed");
  return ms;
};
const first = await find();
const warm = [];
for (let i = 0; i < 9; i++) warm.push(await find());
assert.equal((await client.callTool({ name: "read", arguments: { id: "absent-synthetic-reading" } })).isError, true);
await client.close();
await server?.close();
assert.equal(external, 0);
const diagnostics = local?.snapshot();
if (diagnostics) {
  const has = (op, outcome, phase) => diagnostics.cells.some((c) => c.operation === op && c.outcome === outcome && c.phase === phase);
  assert.ok(has("find", "ok", "first") && has("find", "ok", "reused") && has("read", "failed", "first"));
  if (built) assert.ok(has("request", "ok", "first") && has("request", "ok", "reused"));
}
console.log(JSON.stringify({ mode: off ? "off" : "local", packed, built, connect, first, warmMedian: warm.sort((a, b) => a - b)[4], external, diagnostics }));
