import { auth, foreign, leaving, missing, reader, ready, sql } from "../../../lib/account/server";

export const dynamic = "force-dynamic";

/** Whether there are accounts here, and who is signed in. */
export async function GET() {
  const without = missing();
  if (without.length) return Response.json({ on: false, missing: without });
  try {
    await ready();
    return Response.json({ on: true, reader: await reader() }, { headers: { "cache-control": "no-store" } });
  } catch (e) {
    console.error("account", e instanceof Error ? e.name : "unknown");
    return Response.json({ on: false, missing: [] }, { status: 503 });
  }
}

/**
 * Deletes the account: first what is kept for it, then the address. Whoever is stopped between the two can ask again.
 * Then once more what is kept, for what another request added in between. After that nothing can be added (`staying`).
 */
export async function DELETE(request: Request) {
  const no = (status: number, why: string) => Response.json({ why }, { status, headers: { "cache-control": "no-store" } });
  if (foreign(request)) return no(403, "foreign");
  try {
    const who = await reader();
    if (!who) return no(401, "signin");
    if (new URL(request.url).searchParams.get("reader") !== who.id) return no(409, "reader");
    await ready();
    const db = sql();
    const empty = () =>
      db.transaction([
        leaving(who.id),
        db`delete from study_reviews where reader = ${who.id}`,
        db`delete from study_handwriting where reader = ${who.id}`,
        db`delete from study_assistants where reader = ${who.id}`,
        db`delete from study_editorial where reader = ${who.id}`,
        db`delete from study_editors where email = ${who.email.toLowerCase()}`,
        db`delete from study_readers where reader = ${who.id}`,
      ]);
    await empty();
    // Neon may refuse this when the sign-in is not recent. Its table is in our database, and its sessions go with the row.
    const { error } = await auth().deleteUser();
    if (error) await db`delete from neon_auth."user" where id::text = ${who.id}`;
    await empty();
    return Response.json({ done: true });
  } catch (e) {
    console.error("delete account", e instanceof Error ? `${e.name} ${"code" in e ? e.code : ""}` : "unknown");
    return no(500, "failed");
  }
}
