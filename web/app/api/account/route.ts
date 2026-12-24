import { missing, reader, sql } from "../../../lib/account/server";

export const dynamic = "force-dynamic";

/** Whether there are accounts here, and who is signed in. */
export async function GET() {
  const without = missing();
  if (without.length) return Response.json({ on: false, missing: without });
  try {
    await sql()`select 1`;
    return Response.json({ on: true, reader: await reader() }, { headers: { "cache-control": "no-store" } });
  } catch (e) {
    console.error("account", e instanceof Error ? e.name : "unknown");
    return Response.json({ on: false, missing: [] }, { status: 503 });
  }
}
