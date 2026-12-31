// What the site tells Vercel's count of visits about how it went for a reader: two kinds of events, both made here
// from a closed list of words. `page`, once for each page loaded, says how fast it was, in steps. `failed` says which
// part of our code broke. OBSERVABILITY.md names all of it, and the privacy page tells readers.
import { onCLS, onINP, onLCP, onTTFB, type Seen } from "next/dist/compiled/web-vitals";
import { bucket, shifts, times, type Operation } from "./aggregate";
import { failed } from "./failed";
import { attach } from "./probe";
import type { Early } from "./start";

/** A reader loses something when one of these fails. */
const MATTERS: Operation[] = ["save", "progress", "load", "placement", "sync", "recovery"];
const MOST = 5;

/** Like the part of it in @vercel/analytics: what is said before the script has come waits. */
function tell(name: "page" | "failed", data: Record<string, string>) {
  const w = window as { va?: (...said: unknown[]) => void; vaq?: unknown[][] };
  w.va ??= (...said) => void (w.vaq ??= []).push(said);
  w.va("event", { name, data: { ...data, build: process.env.ARCHE_BUILD ?? "unknown" } });
}

/** The nearest name in our own style sheets for what was touched: a word of ours, not of the page's text. */
export function touched(el: Element | null | undefined): string {
  const named = el?.closest?.("[class]");
  const name = named?.getAttribute("class")?.trim().split(/\s+/)[0] ?? "";
  return named && /^[a-z][a-z0-9_-]{0,40}$/i.test(name) ? `${named.localName}.${name}` : "unknown";
}

export function watch(early: Early) {
  const told = new Set<string>();
  const fail = (what: string, where: string) => {
    const key = `${what} ${where}`;
    if (told.has(key) || told.size >= MOST) return;
    told.add(key);
    tell("failed", { what, where });
  };
  const threw = (what: unknown) => {
    // Without a connection a request fails, and nothing is broken.
    if (!navigator.onLine) return;
    const f = failed(what, location.origin);
    if (f) fail(f.what, f.where);
  };
  early.threw = threw;
  for (const [what] of early.thrown.splice(0)) threw(what);
  attach(({ operation, outcome }) => {
    if ((outcome === "failed" || outcome === "timeout") && MATTERS.includes(operation) && navigator.onLine) fail(operation, outcome);
  });

  const page: Record<string, string> = {};
  const all = { reportAllChanges: true };
  onTTFB((m: Seen) => void (page.answer = bucket(m.value, times, "ms")));
  onLCP((m: Seen) => void (page.shown = bucket(m.value, times, "ms")), all);
  onCLS((m: Seen) => void (page.jumps = bucket(m.value, shifts)), all);
  onINP((m: Seen) => {
    page.touch = bucket(m.value, times, "ms");
    if (m.value > 200) page.slow = touched(m.entries[0]?.target);
    else delete page.slow;
  }, all);
  // The first time it is hidden: on a phone that is often the last that a page hears.
  const done = () => {
    if (document.visibilityState !== "hidden" || !Object.keys(page).length) return;
    document.removeEventListener("visibilitychange", done);
    tell("page", page);
  };
  document.addEventListener("visibilitychange", done);
}
