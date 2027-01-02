// How far a reader has come in each pile of drills, and what they answered. Kept in this browser, where
// it can be read at once; store.ts joins it to the reader's records, and so to their account.
import { begin } from "../diagnostics/probe.ts";
import { drawer, reader, type Reader } from "./reader.ts";
import { DOOR, TRAIL } from "./trail.ts";

const STORE = "arche-drills";
const NEXT = "arche-next";
/** Where `/next` keeps what a reader said, beside the answers: lib/study/next.ts. */
export const saidAt = (r: Reader | null = reader) => drawer(NEXT, r);
/**
 * As many answers are kept at hand as they were given, and of so many altogether what `/next` needs: about which drill,
 * when, and how it went. That is years of work and about a megabyte. The records have all of them, whole.
 */
export const WHOLE = 1000;
export const AT_HAND = 10_000;

const DONE = "arche-done";
const KEPT = "arche-done-kept";
/** Calls f when answers or what was said have come from another window or another device. */
export function onDone(f: () => void): () => void {
  window.addEventListener(DONE, f);
  window.addEventListener("storage", f);
  return () => {
    window.removeEventListener(DONE, f);
    window.removeEventListener("storage", f);
  };
}
/** Calls f when something was kept here. Only store.ts asks. */
export const onKept = (f: () => void) => window.addEventListener(KEPT, f);
export const toldKept = () => void window.dispatchEvent(new Event(KEPT));

export type Result = "right" | "helped" | "wrong";
export interface Logged {
  drill: string;
  case?: string;
  result: Result;
  /** Missing in what is kept at hand of an old answer. */
  given?: unknown;
  at: number;
  /** Asked by the page `/next` and not on the reading's own page; `p` is how probable a right answer seemed before. */
  by?: "next";
  p?: number;
}
export interface Kept {
  v: 1;
  piles: Record<string, Result[]>;
  /** Cases already met, by family. */
  met: Record<string, string[]>;
  /** The last answers, each with the drill's id, so that they can be understood later. */
  log: Logged[];
}

export function drilled(r: Reader | null = reader): Kept {
  try {
    const k = JSON.parse(localStorage.getItem(drawer(STORE, r)) ?? "null") as Kept | null;
    if (k?.v === 1) return k;
  } catch {
    // A private window, or something unreadable: begin anew.
  }
  return { v: 1, piles: {}, met: {}, log: [] };
}

export function keep(change: (k: Kept) => void) {
  const k = drilled();
  change(k);
  const end = begin("progress");
  const saved = put(drawer(STORE, reader), k);
  end?.(saved ? "ok" : "failed");
  if (saved) toldKept();
}
const brief = ({ drill, case: c, result, at, by }: Logged): Logged => ({ drill, ...(c !== undefined && { case: c }), result, at, ...(by && { by }) });
/** The answers as they are kept at hand. */
export const atHand = (log: Logged[]): Logged[] => log.slice(-AT_HAND).map((l, i, all) => (i < all.length - WHOLE ? brief(l) : l));
function put(at: string, k: Kept) {
  // If there is no room for all of them, the latest are kept.
  for (const log of [atHand(k.log), k.log.slice(-WHOLE)])
    try {
      localStorage.setItem(at, JSON.stringify({ ...k, log }));
      return true;
    } catch {
      // Tried again with less, below. If nothing can be kept here, the drill works all the same.
    }
  return false;
}

/** Takes in what the records have beside what is here, and tells the page if that is news. */
export function arrived(kept: Kept, said: unknown) {
  const was = [localStorage.getItem(drawer(STORE, reader)), localStorage.getItem(saidAt())];
  if (was[0] || kept.log.length || Object.keys(kept.piles).length || Object.keys(kept.met).length) put(drawer(STORE, reader), kept);
  if (said) localStorage.setItem(saidAt(), JSON.stringify(said));
  if (was[0] !== localStorage.getItem(drawer(STORE, reader)) || was[1] !== localStorage.getItem(saidAt())) window.dispatchEvent(new Event(DONE));
}

/** Leaves nothing of a reader, or of nobody in particular, in this browser. */
export const forget = (r: Reader | null) => {
  localStorage.removeItem(drawer(STORE, r));
  localStorage.removeItem(saidAt(r));
  localStorage.removeItem(drawer(TRAIL, r));
  localStorage.removeItem(drawer(DOOR, r));
  window.dispatchEvent(new Event(DONE));
};
