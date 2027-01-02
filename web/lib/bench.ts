// A proof on the bench: the lines of a proof, what each uses, and what happens when a condition is taken away.
// The format is described in library/pages/README.md, "The proof on the bench".

export interface Without {
  /** What holds in place of the condition. */
  instead: string;
  /** The numbers of the lines that still follow. The first of the others is what the reader looks for. */
  stands: number[];
  why: string;
  still: string;
  example: string;
}
export interface BenchView {
  conditions: { id: string; says: string }[];
  /** `uses`: conditions by their id, earlier lines by their number. */
  lines: { says: string; uses: (string | number)[] }[];
  without: Record<string, Without>;
}

export const uses = (b: BenchView, line: number) => b.lines[line - 1].uses;
/** All that a line rests on, through the lines before it. */
export function rests(b: BenchView, line: number, seen = new Set<string | number>()): Set<string | number> {
  for (const u of uses(b, line)) {
    seen.add(u);
    if (typeof u === "number") rests(b, u, seen);
  }
  return seen;
}
export const firstLost = (b: BenchView, w: Without) => b.lines.findIndex((_, i) => !w.stands.includes(i + 1)) + 1;
