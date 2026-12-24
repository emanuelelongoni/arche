import "server-only";
// Accounts and the database. Both are set up by the owner (SETUP.md, part 2) and reach us as
// environment variables; where one is missing, as on a laptop, the site works without accounts.
import { createNeonAuth } from "@neon/auth/next/server";
import { neon, type NeonQueryFunction } from "@neondatabase/serverless";

const NEEDED = ["DATABASE_URL", "NEON_AUTH_BASE_URL", "NEON_AUTH_COOKIE_SECRET"] as const;
/** The names of the settings that are missing or cannot be right. Never their values. */
export const missing = (): string[] => NEEDED.filter((n) => !process.env[n] || (n === "NEON_AUTH_COOKIE_SECRET" && process.env[n]!.length < 32));

let made: ReturnType<typeof createNeonAuth> | null = null;
/** Made at the first use and not when the site is built, which must also work without the settings. */
export const auth = () => (made ??= createNeonAuth({ baseUrl: process.env.NEON_AUTH_BASE_URL!, cookies: { secret: process.env.NEON_AUTH_COOKIE_SECRET! } }));

export async function reader(): Promise<{ id: string; email: string } | null> {
  if (missing().length) return null;
  const { data } = await auth().getSession();
  return data?.user ? { id: data.user.id, email: data.user.email } : null;
}

let asked: NeonQueryFunction<false, false> | null = null;
export const sql = () => (asked ??= neon(process.env.DATABASE_URL!));
