/**
 * Reads the library when the server starts, so that nobody waits for it at the first atom. Not on
 * Vercel: a server starts there because somebody is waiting already, perhaps only to sign in, and
 * each page reads what it needs.
 */
export async function register() {
  if (process.env.NEXT_RUNTIME !== "nodejs" || process.env.VERCEL) return;
  const { warm } = await import("./lib/warm");
  warm();
}
