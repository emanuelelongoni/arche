import "server-only";
// Who may comment as an editor. EDITORS (SETUP.md) names the first ones by their addresses, and these may tag others,
// who stand in the table study_editors. No address of an editor belongs in the repository, which is public.
import { reader, ready, sql } from "./server";

const named = () => (process.env.EDITORS ?? "").toLowerCase().split(/[\s,]+/).filter(Boolean);
export interface Editor {
  id: string;
  email: string;
  /** Named in the setting, and so allowed to tag others. */
  keeper: boolean;
}

/** The editor who asks, or null. Asked of the database each time, so that a tag taken away counts at once. */
export async function editor(): Promise<Editor | null> {
  const who = await reader();
  if (!who) return null;
  await ready();
  // An address counts only once its owner has shown that they read its mail.
  const [row] = await sql()`
    select lower(u.email) as email, exists (select 1 from study_editors as e where e.email = lower(u.email)) as tagged
    from neon_auth."user" as u where u.id::text = ${who.id} and u."emailVerified"`;
  if (!row) return null;
  const keeper = named().includes(row.email as string);
  return keeper || row.tagged ? { id: who.id, email: row.email as string, keeper } : null;
}
export const keepers = named;
