import "server-only";
// Accounts and the database. Both are set up by the owner (SETUP.md, part 2) and reach us as
// environment variables; where one is missing, as on a laptop, the site works without accounts.
import { createHmac } from "node:crypto";
import { createNeonAuth } from "@neon/auth/next/server";
import { neon, type NeonQueryFunction } from "@neondatabase/serverless";

const NEEDED = ["DATABASE_URL", "NEON_AUTH_BASE_URL"];
/** The names of the settings that are missing or cannot be right. Never their values. */
export const missing = (): string[] => NEEDED.filter((n) => !process.env[n]);

/**
 * Signs the cookie that remembers who is signed in. NEON_AUTH_COOKIE_SECRET sets it; without that it
 * is derived from the address of the database, which holds a password and is known only to the server.
 * When it changes, the short-lived copy of the session is asked for again and nobody is signed out.
 */
const secret = () => {
  const own = process.env.NEON_AUTH_COOKIE_SECRET;
  return own && own.length >= 32 ? own : createHmac("sha256", process.env.DATABASE_URL!).update("arche session cookie").digest("hex");
};

let made: ReturnType<typeof createNeonAuth> | null = null;
/** Made at the first use and not when the site is built, which must also work without the settings. */
export const auth = () => (made ??= createNeonAuth({ baseUrl: process.env.NEON_AUTH_BASE_URL!, cookies: { secret: secret() } }));

export async function reader(): Promise<{ id: string; email: string } | null> {
  if (missing().length) return null;
  const { data } = await auth().getSession();
  return data?.user ? { id: data.user.id, email: data.user.email } : null;
}

let asked: NeonQueryFunction<false, false> | null = null;
export const sql = () => (asked ??= neon(process.env.DATABASE_URL!));
