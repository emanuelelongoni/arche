// An assistant asks to see a reader's study: from the refused request to the reader's yes, and to its end.
// The provider is Better Auth's own, which Neon runs, in the stand-in (oauth.mjs). Neon itself is not tested.
import { Client, StreamableHTTPClientTransport, UnauthorizedError, type OAuthClientProvider } from "@modelcontextprotocol/client";
import { expect, test, type Page } from "@playwright/test";
import { board, device, settled, signIn, write } from "./account";

const NEON = "http://localhost:3178";
const sql = async (query: string, params: unknown[] = []) => ((await (await fetch(`${NEON}/sql`, { method: "POST", body: JSON.stringify({ query, params }) })).json()) as { rows: string[][] }).rows;

/** An assistant with a memory of its own, as Claude has. */
function assistant(site: string, name = "Test assistant", back = "https://assistant.example/back") {
  const kept: Record<string, unknown> = {};
  const provider: OAuthClientProvider = {
    redirectUrl: back,
    clientMetadata: { client_name: name, redirect_uris: [back], token_endpoint_auth_method: "none", grant_types: ["authorization_code", "refresh_token"], response_types: ["code"] },
    state: () => "a state",
    clientInformation: () => kept.client as never,
    saveClientInformation: (c) => void (kept.client = c),
    tokens: () => kept.tokens as never,
    saveTokens: (t) => void (kept.tokens = t),
    redirectToAuthorization: (u) => void (kept.to = u.href),
    saveCodeVerifier: (v) => void (kept.verifier = v),
    codeVerifier: () => kept.verifier as string,
    saveDiscoveryState: (d) => void (kept.found = d),
    discoveryState: () => kept.found as never,
  };
  const line = () => new StreamableHTTPClientTransport(new URL("/mcp", site), { authProvider: provider });
  const ask = async (tool = "my_study", args = {}) => {
    const client = new Client({ name, version: "0" });
    await client.connect(line());
    try {
      return ((await client.callTool({ name: tool, arguments: args })).content as { text: string }[])[0].text;
    } finally {
      await client.close();
    }
  };
  return { kept, ask, finish: (url: string) => line().finishAuth(new URL(url).searchParams) };
}
/** Whoever is sent to the assistant's address stops there. */
const stopAt = (page: Page) => page.route("https://assistant.example/**", (r) => r.fulfill({ body: "back at the assistant" }));
async function connect(page: Page, a: ReturnType<typeof assistant>) {
  await expect(a.ask()).rejects.toThrow(UnauthorizedError);
  await stopAt(page);
  await page.goto(a.kept.to as string);
}
async function allow(page: Page, a: ReturnType<typeof assistant>) {
  await page.getByRole("button", { name: "Allow", exact: true }).click();
  await page.waitForURL("https://assistant.example/**");
  await a.finish(page.url());
}

test("a reader lets an assistant in, and ends it", async ({ browser, baseURL }) => {
  const page = await device(browser);
  const a = assistant(baseURL!);
  // The library asks for nothing.
  expect(await a.ask("find", { query: "Lagrange's theorem" })).toContain("(grp.cosets.lagrange)");
  expect(a.kept.to).toBeUndefined();
  await connect(page, a);
  expect(new URL(a.kept.to as string).searchParams.get("scope")).toBe("offline_access");
  // Not signed in yet.
  await page.getByLabel("Your email address").fill("lets@example.org");
  await page.getByRole("button", { name: "Send me a code" }).click();
  await page.getByLabel(/The code we sent/).fill("123456");
  await page.getByRole("button", { name: "Sign in" }).click();
  await page.waitForURL("**/connect/allow?*");
  await expect(page.getByText("calls itself Test assistant")).toBeVisible();
  await expect(page.getByText("lets@example.org")).toBeVisible();
  await expect(page.getByText("assistant.example")).toBeVisible();
  await allow(page, a);
  expect(await a.ask()).toContain("nothing");
  await expect(a.ask("keep_note", { title: "a", text: "b" })).rejects.toThrow();

  await board(page);
  await write(page, 300);
  await settled(page);
  await page.goto("/account");
  const row = page.getByRole("listitem").filter({ hasText: "Test assistant" });
  await expect(row).toContainText("last looked on");
  await row.getByRole("button", { name: "End the access of Test assistant" }).click();
  await expect(page.getByText(/It can no longer see your study/)).toBeVisible();
  // Its token is still good in itself, and it can get new ones, but none helps.
  await expect(a.ask()).rejects.toThrow("401");
  // Connected once more it has to ask again.
  delete a.kept.tokens;
  await expect(a.ask()).rejects.toThrow(UnauthorizedError);
  await page.goto(a.kept.to as string);
  await page.waitForURL("**/connect/allow?*");
  await allow(page, a);
  expect(await a.ask()).toBeTruthy();
});

test("who says no gives nothing", async ({ browser, baseURL }) => {
  const page = await device(browser);
  await signIn(page, "refuses");
  const a = assistant(baseURL!);
  await connect(page, a);
  await page.getByRole("button", { name: "Do not allow" }).click();
  await page.waitForURL("https://assistant.example/**");
  expect(page.url()).toContain("error=access_denied");
  expect(await sql("select count(*) from study_assistants where reader = 'user-refuses'")).toEqual([["0"]]);
});

test("an assistant sees its own reader, all their answers, and no longer once the account is gone", async ({ browser, baseURL }) => {
  const [page, other] = await Promise.all([device(browser), device(browser)]);
  await signIn(page, "studies");
  await signIn(other, "neighbour");
  const at = Date.now() - 40 * 864e5;
  const log = async (who: string, drill: string) => {
    await sql("insert into study_readers (reader, version) values ($1, 0) on conflict do nothing", [who]);
    const paper = { v: 1, id: "done:log-2026-11", title: "Exercises", strokes: [], things: [{ id: "a", at: "", x: 0, y: 0, type: "object", name: "answer", state: { drill, result: "wrong", given: null, at } }], made: at, changed: at };
    await sql("insert into study_papers (reader, id, version, size, body) values ($1, $2, 999, 100, $3)", [who, paper.id, JSON.stringify(paper)]);
  };
  await log("user-studies", "grp.cosets.lagrange/below-six");
  await log("user-neighbour", "grp.cosets.lagrange/not-theirs");
  // Many pages with nothing but highlights take no place from what the reader wrote, and are not named.
  const page_ = async (n: number, thing: object) => {
    const paper = { v: 2, id: `page:/p${n}`, title: `Page number ${n}`, strokes: [], things: [{ id: "t", at: "", x: 0, y: 0, source: "", hand: null, ...thing }], made: at, changed: at };
    await sql("insert into study_papers (reader, id, version, size, body) values ('user-studies', $1, $2, 100, $3)", [paper.id, 1000 + n, JSON.stringify(paper)]);
  };
  await page_(0, { type: "text", source: "a note from before" });
  for (let n = 1; n <= 41; n++) await page_(n, { type: "mark", ink: "canopy", anchor: { kind: "Words", quote: "marked", before: "", after: "", way: "body", heading: null } });
  await sql("insert into study_reviews (reader, exercise, source, remarks, outcome, disputed) values ('user-studies', 'grp.cosets.lagrange/below-six', 'x', $1, 'gap', false), ('user-studies', 'grp.cosets.lagrange/below-six', 'x', $2, 'error', true)", [
    JSON.stringify([{ kind: "gap", quote: "so it is cyclic", text: "Why?" }]),
    JSON.stringify([{ kind: "error", quote: "", text: "a disputed remark" }]),
  ]);
  const a = assistant(baseURL!);
  await connect(page, a);
  await page.waitForURL("**/connect/allow?*");
  await allow(page, a);
  const told = await a.ask();
  expect(told).toContain("grp.cosets.lagrange/below-six");
  expect(told).toContain("so it is cyclic");
  expect(told).toContain("a note from before");
  expect(told).not.toMatch(/Page number [1-9]|not-theirs|disputed remark|example\.org|user-/);
  expect(told).toMatch(/They last answered an exercise at 20/);

  await page.goto("/account");
  await page.getByRole("button", { name: "Delete my account" }).click();
  await page.getByRole("button", { name: "Delete my account for good" }).click();
  await expect(page.getByLabel("Your email address")).toBeVisible();
  expect(await sql("select count(*) from study_assistants where reader = 'user-studies'")).toEqual([["0"]]);
  await expect(a.ask()).rejects.toThrow();
});

test("what is not in order is refused", async ({ browser, request, baseURL }) => {
  const headers = { accept: "application/json, text/event-stream", "mcp-protocol-version": "2025-06-18" };
  const call = { jsonrpc: "2.0", id: 1, method: "tools/call", params: { name: "my_study", arguments: {} } };
  for (const [data, authorization] of [[call, ""], [call, "Bearer nonsense"], [[{ ...call, params: { name: "find" } }, call], ""]] as const) {
    const r = await request.post("/mcp", { headers: { ...headers, ...(authorization && { authorization }) }, data });
    expect(r.status()).toBe(401);
    expect(r.headers()["www-authenticate"]).toContain(`resource_metadata="${baseURL}/.well-known/oauth-protected-resource/mcp"`);
  }
  for (const path of ["", "/mcp"]) expect(await (await request.get(`/.well-known/oauth-protected-resource${path}`)).json()).toMatchObject({ resource: `${baseURL}/mcp`, scopes_supported: ["offline_access"] });
  expect((await request.get("/connect/allow")).headers()["content-security-policy"]).toBe("frame-ancestors 'none'");

  const page = await device(browser);
  await signIn(page, "careful");
  const post = (from: string, data: object) => page.request.post("/api/connector", { headers: { "sec-fetch-site": from }, data });
  expect((await post("cross-site", { query: "client_id=x", accept: true })).status()).toBe(403);
  // A request that Neon did not sign lets nobody in.
  expect((await post("same-origin", { query: "client_id=x&redirect_uri=https%3A%2F%2Fevil.example", accept: true })).status()).toBe(410);
  expect(await sql("select count(*) from study_assistants where reader = 'user-careful'")).toEqual([["0"]]);
  await page.goto("/connect/allow");
  await expect(page.getByText("This request has run out.")).toBeVisible();
  await expect(page.getByRole("button", { name: "Allow", exact: true })).toHaveCount(0);
});
