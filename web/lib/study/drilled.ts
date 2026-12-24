// How far a reader has come in each pile of drills, and what they answered. Kept in this browser only.
const STORE = "arche-drills";
/** What `/next` keeps beside the answers: lib/study/next.ts. */
export const NEXT = "arche-next";

export type Result = "right" | "helped" | "wrong";
export interface Logged {
  drill: string;
  case?: string;
  result: Result;
  given: unknown;
  at: number;
  /** Asked by the page `/next` and not on the reading's own page; `p` is how probable a right answer seemed before. */
  by?: "next";
  p?: number;
}
interface Kept {
  v: 1;
  piles: Record<string, Result[]>;
  /** Cases already met, by family. */
  met: Record<string, string[]>;
  /** The last answers, each with the drill's id, so that they can be understood later. */
  log: Logged[];
}

export function drilled(): Kept {
  try {
    const k = JSON.parse(localStorage.getItem(STORE) ?? "null") as Kept | null;
    if (k?.v === 1) return k;
  } catch {
    // A private window, or something unreadable: begin anew.
  }
  return { v: 1, piles: {}, met: {}, log: [] };
}

export function keep(change: (k: Kept) => void) {
  const k = drilled();
  change(k);
  k.log.splice(0, k.log.length - 1000);
  try {
    localStorage.setItem(STORE, JSON.stringify(k));
  } catch {
    // Nothing can be kept here; the drill works all the same.
  }
}

/** Leaves nothing for the next person at this computer. */
export const forget = () => {
  localStorage.removeItem(STORE);
  localStorage.removeItem(NEXT);
};
