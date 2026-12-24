// The connector as an assistant meets it on the built site.
import { Client, StreamableHTTPClientTransport } from "@modelcontextprotocol/client";
import { expect, test } from "@playwright/test";

test("anybody's assistant can use the library, and gets no tool about a reader", async ({ baseURL }) => {
  const client = new Client({ name: "test", version: "0" });
  await client.connect(new StreamableHTTPClientTransport(new URL("/mcp", baseURL)));
  expect((await client.listTools()).tools.map((t) => t.name)).toEqual(["find", "read", "connections", "answer_key"]);
  const ask = async (name: string, args: Record<string, unknown>) => ((await client.callTool({ name, arguments: args })).content as { text: string }[])[0].text;
  expect(await ask("find", { query: "Lagrange's theorem" })).toContain("(grp.cosets.lagrange)");
  expect(await ask("read", { id: "dev.grp.actions.burnside.counting-orbits" })).toContain("A grid of marks");
  expect(await ask("connections", { id: "grp.cosets.lagrange" })).toContain("It needs");
  expect(await ask("answer_key", { exercise: "grp.cosets.lagrange/below-six" })).toContain("What any correct answer must establish");
  await client.close();
});

test("the older protocol is answered too, and a long question is not", async ({ request }) => {
  const headers = { accept: "application/json, text/event-stream" };
  const hello = { jsonrpc: "2.0", id: 1, method: "initialize", params: { protocolVersion: "2025-06-18", capabilities: {}, clientInfo: { name: "test", version: "0" } } };
  const reply = await request.post("/mcp", { headers, data: hello });
  expect(reply.status()).toBe(200);
  expect(await reply.text()).toContain('"serverInfo"');
  expect((await request.post("/mcp", { headers, data: { ...hello, long: "x".repeat(70_000) } })).status()).toBe(413);
});
