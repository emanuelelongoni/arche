// What the site tells Vercel's count of visits about how it went for a reader: two kinds of events, both made here
// from a closed list of words. `page`, once for each page loaded, says how fast it was, in steps. `failed` says which
// part of our code broke. OBSERVABILITY.md names all of it, and the privacy page tells readers.
import { onCLS, onINP, onLCP, onTTFB, type Seen } from "next/dist/compiled/web-vitals";
import { bucket, shifts, times, type Operation } from "./aggregate";
import { clean } from "./bare";
import { failed } from "./failed";
import { attach } from "./probe";
import type { Early } from "./start";

/** A reader loses something when one of these fails. */
const MATTERS: Operation[] = ["save", "progress", "load", "placement", "sync", "recovery"];
const MOST = 5;
/** So many times in a row the account was not reached. Once is a train in a tunnel. */
const AWAY = 3;
/** The kinds of pages, by the first part of the address. */
const PAGES = ["about", "account", "arc", "atlas", "atom", "board", "connect", "crown", "day", "desk", "drill", "false", "family", "find", "guide", "inquiry", "library", "map", "mistake", "next", "offline", "plan", "privacy", "read", "reports", "subject", "techniques", "treatise", "views", "way"];
let cleaned = false;

export function kind(path: string): string {
  const first = path.split("/")[1];
  return first ? (PAGES.includes(first) ? first : "other") : "home";
}

/** Like the part of it in @vercel/analytics: what is said before the script has come waits. */
function tell(name: "page" | "failed", data: Record<string, string>) {
  const w = window as { va?: (...said: unknown[]) => void; vaq?: unknown[][] };
  w.va ??= (...said) => void (w.vaq ??= []).push(said);
  // An error can come before the count of visits does. Its address is cleaned all the same.
  if (!cleaned) w.va("beforeSend", clean);
  cleaned = true;
  w.va("event", { name, data: { ...data, build: process.env.ARCHE_BUILD ?? "unknown" } });
}

/** The nearest style name of what was touched: a word of whoever wrote the page's code, never of its text. */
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
  let away = 0;
  attach(({ operation, outcome }) => {
    if (operation === "sync") {
      if (["ok", "recovered", "unknown", "refused", "cancelled"].includes(outcome)) away = 0;
      // The account did not take it, and will not the next time either.
      if (outcome === "refused") fail("sync", "refused");
      if ((outcome === "failed" || outcome === "timeout") && navigator.onLine && ++away >= AWAY) fail("sync", outcome);
      return;
    }
    if ((outcome === "failed" || outcome === "timeout") && MATTERS.includes(operation) && navigator.onLine) fail(operation, outcome);
  });

  // The speed is that of the page that was loaded, and it is told on the page that the reader has reached by then.
  const page: Record<string, string> = {};
  const from = kind(new URL(performance.getEntriesByType("navigation")[0]?.name || location.href).pathname);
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
    tell("page", { from, ...page });
  };
  document.addEventListener("visibilitychange", done);
}
