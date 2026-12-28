import { assistants, decide, door, goOn, nameOf, shutOut } from "../../../lib/account/assistants";
import { foreign, reader } from "../../../lib/account/server";

export const dynamic = "force-dynamic";

const answer = (body: object, status = 200) => Response.json(body, { status, headers: { "cache-control": "no-store" } });
const failed = (e: unknown) => (console.error("connector", e instanceof Error ? e.name : "unknown"), answer({ why: "failed" }, 502));

/** The address of the connector and the assistants that the reader let in; with `client`, what that one calls itself. */
export async function GET(request: Request) {
  const at = door();
  if (!at) return answer({ on: false });
  try {
    const who = await reader();
    if (!who) return answer({ on: true, address: at.resource, assistants: [] });
    const client = new URL(request.url).searchParams.get("client");
    return answer({ on: true, address: at.resource, assistants: await assistants(who.id), ...(client && { name: await nameOf(client) }) });
  } catch (e) {
    return failed(e);
  }
}

/** Goes on after the sign-in, or takes the reader's yes or no. `query` is what Neon put behind the address of the page. */
export async function POST(request: Request) {
  if (foreign(request)) return answer({ why: "foreign" }, 403);
  if (!door()) return answer({ why: "off" }, 501);
  try {
    const who = await reader();
    if (!who) return answer({ why: "signin" }, 401);
    const { query, accept } = ((await request.json().catch(() => null)) ?? {}) as { query?: unknown; accept?: unknown };
    if (typeof query !== "string" || query.length > 8000 || !["boolean", "undefined"].includes(typeof accept)) return answer({ why: "unread" }, 400);
    const url = typeof accept === "boolean" ? await decide(who.id, query, accept) : await goOn(who.id, query);
    return url ? answer({ url }) : answer({ why: "over" }, 410);
  } catch (e) {
    return failed(e);
  }
}

/** Ends the access of one assistant, at once. */
export async function DELETE(request: Request) {
  if (foreign(request)) return answer({ why: "foreign" }, 403);
  try {
    const who = await reader();
    if (!who) return answer({ why: "signin" }, 401);
    await shutOut(who.id, new URL(request.url).searchParams.get("client") ?? "");
    return answer({ done: true });
  } catch (e) {
    return failed(e);
  }
}
