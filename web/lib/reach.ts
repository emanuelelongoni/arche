/** The heading under which a comparison of proofs says what else its idea proves, and where it stops. */
export const REACH = "How far it reaches";

/**
 * A comparison of proofs has two readers. How the proofs differ is for one who has read them.
 * How far an idea reaches is for everybody, so the page shows it as a section of its own.
 * What follows the heading belongs to it, up to the end of the text.
 */
export function splitReach(body: string): { differ: string; reach: string } {
  const lines = body.split("\n");
  const at = lines.findIndex((l) => l.trim() === `*${REACH}*`);
  if (at < 0) return { differ: body, reach: "" };
  return { differ: lines.slice(0, at).join("\n").trim(), reach: lines.slice(at + 1).join("\n").trim() };
}
