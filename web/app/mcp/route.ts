// The connector: Archē for a reader's own assistant, over MCP. It gives everybody what the pages give everybody,
// without an account. Who asks is looked at only for `my_study`, which needs the reader's sign-in and their yes.
// Our server asks no model; the assistant is the reader's.
import { createMcpHandler } from "@modelcontextprotocol/server";
import { loadSkills } from "@modelcontextprotocol/server/ext/skills/node";
import path from "node:path";
import { door, PRIVATE, whose } from "../../lib/account/assistants";
import { studyOf } from "../../lib/account/study";
import { begin, failure } from "../../lib/diagnostics/probe";
import { archeServer, type Desk } from "../../lib/mcp/server";

export const maxDuration = 30;

let skills: ReturnType<typeof loadSkills> | undefined;
/** A question is short. */
const LONGEST = 64 * 1024;
/** Stands in the list of tools before anybody has signed in, so that an assistant knows what it could ask for. */
const closed: Desk = { study: () => Promise.reject(new Error("Nobody is signed in.")) };
/**
 * What was wrong with a request, in our own words, for the log. The message itself can quote what was asked, so it is not
 * written down. Whatever is not in this list is taken for a fault of ours.
 */
const amiss = (message: string) =>
  ([[/^subscriptions\/listen refused/, "asks to be told of changes"], [/^Unsupported Media Type|^Not Acceptable/, "not the right form"], [/^Rejected inbound request|^Unsupported protocol version/i, "against the protocol"], [/^Parse error|^Invalid Request/, "not readable"]] as const).find(([is]) => is.test(message))?.[1];
const handler = createMcpHandler(async ({ authInfo }) => archeServer(authInfo ? { study: () => studyOf(authInfo.extra!.reader as string) } : door() ? closed : null, [await (skills ??= loadSkills(path.join(/*turbopackIgnore: true*/ process.cwd(), "lib", "mcp", "skills")))]), {
  maxRequestBodySize: LONGEST,
  // Nothing here changes while somebody listens.
  maxSubscriptions: 0,
  onerror: (e) => (amiss(e.message) ? console.warn("mcp", amiss(e.message)) : console.error("mcp", e.name)),
});

/**
 * Requests in one minute from one address. Many readers can stand behind one address, because the apps of an assistant
 * call from its maker's servers. Each server counts for itself, so this stops a runaway program and no attack.
 */
const MOST = 600;
let minute = 0;
let asked = new Map<string, number>();
function tooMany(request: Request): boolean {
  const now = Math.floor(Date.now() / 60_000);
  if (now !== minute) [minute, asked] = [now, new Map()];
  const from = request.headers.get("x-forwarded-for")?.split(",")[0].trim() ?? "";
  const n = (asked.get(from) ?? 0) + 1;
  asked.set(from, n);
  return n > MOST;
}

/** Whether a request calls a tool that is about a reader. */
function asksForReader(body: string): boolean {
  try {
    const all = [JSON.parse(body)].flat() as { method?: unknown; params?: { name?: unknown } }[];
    return all.some((m) => m?.method === "tools/call" && PRIVATE.has(m.params?.name as string));
  } catch {
    return false;
  }
}

function answer(request: Request): Promise<Response> {
  const end = begin("request");
  const pending = handle(request);
  // Return the original promise and leave the stream alone. The tool times its own completion.
  if (end) void pending.then((response) => {
    try {
      const status = response.status;
      if (request.signal.aborted) end("cancelled");
      else if (status === 408 || status === 504) end("timeout");
      else end(response.ok ? "ok" : status < 500 ? "refused" : "failed");
    } catch { end("unknown"); }
  }, (e) => end(failure(e)));
  return pending;
}

async function handle(request: Request): Promise<Response> {
  if (tooMany(request)) return new Response("Too many requests. Try again in a minute.", { status: 429, headers: { "retry-after": "60" } });
  const at = door();
  if (!at || request.method !== "POST" || Number(request.headers.get("content-length")) > LONGEST) return handler.fetch(request);
  const body = await request.text();
  const again = new Request(request.url, { method: "POST", headers: request.headers, body });
  if (!asksForReader(body)) return handler.fetch(again);
  // An assistant offers to sign in only when the request itself is refused, so this comes before the protocol.
  const reader = await whose(request, at);
  if (reader instanceof Response) return reader;
  return handler.fetch(again, { authInfo: { token: "", clientId: "", scopes: [], extra: { reader } } });
}
export { answer as DELETE, answer as GET, answer as POST };
