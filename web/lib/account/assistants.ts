import "server-only";
// Which assistants may see what a reader did. Neon signs the reader in and gives the assistant a token; the list of
// those the reader let in is ours, so that access ends at the moment they end it and not when a token runs out.
import { createMcpAuth, type McpAuth } from "@neon/oauth/mcp";
import { auth, exists, missing, ready, sql, staying } from "./server";

/** What only an assistant with the reader's yes may call. */
export const PRIVATE = new Set(["my_study"]);

let made: McpAuth | null = null;
/**
 * Null until the owner has switched this on (SETUP.md, part 2): CONNECTOR_ADDRESS is the address of the connector, letter
 * for letter as it stands in Neon under "Server URL".
 */
export function door(): McpAuth | null {
  const resource = process.env.CONNECTOR_ADDRESS;
  if (!resource || missing().length) return null;
  // Only leave to stay signed in is asked for: an assistant gets neither the name nor the address of the reader.
  return (made ??= createMcpAuth({ baseUrl: process.env.NEON_AUTH_BASE_URL!, resource, scopesSupported: ["offline_access"] }));
}

/** The reader for whom an assistant asks, or the answer that makes it ask them to sign in. */
export async function whose(request: Request, at: McpAuth): Promise<string | Response> {
  const guard = at.requireBearerAuth({ onError: (e) => console.error("connector", e instanceof Error ? e.name : "unknown") });
  const found = await guard(request);
  if (found instanceof Response) return found;
  if (found.clientId) {
    await ready();
    const known = await sql()`
      update study_assistants set seen = now() where reader = ${found.sub} and client = ${found.clientId} and ${exists(found.sub)} returning reader`;
    if (known.length) return found.sub;
  }
  return guard(new Request(request.url)) as Promise<Response>;
}

export interface Assistant {
  client: string;
  name: string;
  since: string;
  seen: string | null;
}
export async function assistants(reader: string): Promise<Assistant[]> {
  await ready();
  return (await sql()`select client, name, since::text as since, seen::text as seen from study_assistants where reader = ${reader} order by since`) as Assistant[];
}

/** Neon asks a reader once for each assistant and then remembers it. Forgotten, it asks again. */
async function forget(client: string) {
  const { data, error } = await auth().oauth2.getConsents();
  if (error) throw new Error("The consents could not be read.");
  for (const c of (data ?? []) as { id: string; clientId: string }[])
    if (c.clientId === client && (await auth().oauth2.deleteConsent({ id: c.id })).error) throw new Error("A consent could not be taken back.");
}

export async function shutOut(reader: string, client: string) {
  await ready();
  await sql()`delete from study_assistants where reader = ${reader} and client = ${client}`;
  // If this fails nothing is open: `goOn` tries again before the assistant can come back.
  await forget(client).catch((e: unknown) => console.error("connector", e instanceof Error ? e.message : "unknown"));
}

/** What the assistant calls itself. Anybody can call themselves anything, so the page also says where the answer goes. */
export async function nameOf(client: string): Promise<string | null> {
  const { data, error } = await auth().oauth2.publicClient({ query: { client_id: client } });
  return error ? null : ((data as { client_name?: string } | null)?.client_name ?? "").slice(0, 100) || null;
}

/** Where the browser goes next; null if the request has run out or was changed on its way. */
type Next = Promise<string | null>;
const next = ({ data, error }: { data: unknown; error: unknown }) => (error ? null : ((data as { url?: string } | null)?.url ?? null));
const clientOf = (query: string) => new URLSearchParams(query).get("client_id") ?? "";

/** After the reader has signed in. Neon leads to the page that asks them, unless they said yes before. */
export async function goOn(reader: string, query: string): Next {
  const client = clientOf(query);
  if (!(await assistants(reader)).some((a) => a.client === client)) await forget(client);
  return next(await auth().oauth2.continue({ selected: true, oauth_query: query }));
}

/** The reader's answer. Neon has checked its signature on the request before anybody is let in. */
export async function decide(reader: string, query: string, accept: boolean): Next {
  const client = clientOf(query);
  const name = accept ? await nameOf(client) : null;
  const url = next(await auth().oauth2.consent({ accept, oauth_query: query }));
  if (!accept || !url) return url;
  await ready();
  const [, row] = await sql().transaction([
    staying(reader),
    sql()`
      insert into study_assistants (reader, client, name) select ${reader}, ${client}, ${name ?? "An assistant"} where ${exists(reader)}
      on conflict (reader, client) do update set name = excluded.name returning reader`,
  ]);
  return row.length ? url : null;
}
