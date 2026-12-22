/** Reads the library when the server starts, so that nobody waits for it at the first atom. */
export async function register() {
  if (process.env.NEXT_RUNTIME !== "nodejs") return;
  const { warm } = await import("./lib/warm");
  warm();
}
