// The connector: Archē for a reader's own assistant, over MCP. It gives everybody what the pages give everybody,
// without an account, and knows nothing of who asks. Our server asks no model; the assistant is the reader's.
import { createMcpHandler } from "@modelcontextprotocol/server";
import { loadSkills } from "@modelcontextprotocol/server/ext/skills/node";
import path from "node:path";
import { archeServer } from "../../lib/mcp/server";

export const maxDuration = 30;

let skills: ReturnType<typeof loadSkills> | undefined;
const handler = createMcpHandler(async () => archeServer(null, [await (skills ??= loadSkills(path.join(/*turbopackIgnore: true*/ process.cwd(), "lib", "mcp", "skills")))]), {
  // A question is short, and nothing here changes while somebody listens.
  maxRequestBodySize: 64 * 1024,
  maxSubscriptions: 0,
  onerror: (e) => console.error("mcp", e.name),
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

const answer = (request: Request) => (tooMany(request) ? new Response("Too many requests. Try again in a minute.", { status: 429, headers: { "retry-after": "60" } }) : handler.fetch(request));
export { answer as DELETE, answer as GET, answer as POST };
