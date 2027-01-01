"use client";
// Whether this browser's reader is an editor, and what the bar says to the server. The server decides each time; what
// is remembered here only spares the readers who are not editors a question on every page.
import { reader } from "./study/reader";
import type { Comment, Spot } from "./editorial";

const key = () => `arche-editor.${reader!.id}`;
const DAY = 86_400_000;
const remember = (yes: boolean, at = Date.now()) => {
  try {
    localStorage.setItem(key(), JSON.stringify({ yes, at }));
  } catch {}
};

/** Asks once a day at most, and nothing at all for whoever is not signed in. */
export async function isEditor(): Promise<boolean> {
  if (!reader) return false;
  try {
    const { yes, at } = JSON.parse(localStorage.getItem(key()) ?? "{}") as { yes?: boolean; at?: number };
    if (yes || (at && Date.now() - at < DAY)) return !!yes;
  } catch {}
  return !!(await load("/account"));
}

export class Closed extends Error {
  /** Somebody else has changed something since. What is shown here is old. */
  stale = false;
}
/** The comments on a page, or on all. Null when this reader is not an editor. */
export async function load(page?: string, signal?: AbortSignal): Promise<{ keeper: boolean; comments: Comment[] } | null> {
  const r = await fetch(`/api/editorial${page ? `?page=${encodeURIComponent(page)}` : ""}`, { signal });
  // An answer that nobody reads holds its connection open, and with it a page that waits to be still.
  if (!r.ok) await r.text().catch(() => "");
  // Signed out says nothing about who it was, so it is asked again in ten minutes.
  if (r.status === 401) return remember(false, Date.now() - DAY + 600_000), null;
  if (r.status === 403) return remember(false), null;
  if (!r.ok) throw new Error(String(r.status));
  remember(true);
  return (await r.json()) as { keeper: boolean; comments: Comment[] };
}

const WHY: Record<number, string> = {
  401: "You are signed out. Sign in again in another tab, then press Keep. What you wrote is still here.",
  409: "Somebody has changed or deleted some of it since. Look at the new words first.",
  403: "You are not signed in as an editor any more.", 413: "This comment is too long.", 429: "Those are too many comments for one day." };
async function send(method: string, what: object | null, query = "") {
  const r = await fetch(`/api/editorial${query}`, { method, ...(what && { headers: { "content-type": "application/json" }, body: JSON.stringify(what) }) }).catch(() => null);
  if (r?.ok) return;
  const no = new Closed((r && WHY[r.status]) ?? "It could not be sent. What you wrote is still here.");
  no.stale = r?.status === 409;
  throw no;
}
const states = (some: Comment[]) => some.map(({ id, changed }) => ({ id, changed }));
export const keep = (c: { id: string; page: string; title: string; spot: Spot | null; words: string }) => send("POST", c);
export const drop = (id: string) => send("DELETE", null, `?id=${id}`);
export const settle = (c: Comment, settled: boolean) => send("PATCH", { comments: states([c]), settled });
export const handed = (some: Comment[]) => send("PATCH", { comments: states(some), handed: true });
