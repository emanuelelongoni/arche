import { aggregate, type Outcome, type Point, type Route, type Snapshot } from "./aggregate";
import { attach, count } from "./probe";
import { route, type Early } from "./start";

declare global {
  interface Window {
    __archeDiagnostics?: { snapshot(): Snapshot; finish(): Snapshot };
  }
}

function network(): Point["network"] {
  try {
    if (!navigator.onLine) return "offline";
    const type = (navigator as { connection?: { effectiveType?: string } }).connection?.effectiveType;
    if (type === "4g") return "fast";
    if (type === "3g" || type === "2g" || type === "slow-2g") return "slow";
  } catch {}
  return "unknown";
}

export interface View { at: Route; since: number; hydrated: boolean }

/** Counts in this tab alone, for whoever works on the site. start.ts has already seen that the tab asked for it. */
export function arm(early: Early) {
  let stop: (() => void) | undefined;
  let events: AbortController | undefined;
  const detach = () => {
    early.mounted = undefined;
    early.threw = () => {};
    stop?.();
    try { events?.abort(); } catch {}
  };
  try {
    const local = aggregate(process.env.NODE_ENV === "production" ? "built" : "dev");
    const initial = route();
    const view: View = { at: initial, since: 0, hydrated: early.hydrated };
    const device = innerWidth < 768 ? "small" : "large";
    let closed = false, failed = false, usable = false;
    // What came before, such as a fast placement failure or an initial sync, was held and is counted now.
    stop = attach(({ operation, outcome, ms, size, route: startedOn }) => {
      if (outcome === "failed" && ["javascript", "rejection", "boundary"].includes(operation)) failed = true;
      if (operation === "controls" && outcome === "ok") usable = true;
      const documentWide = ["session", "LCP", "INP", "CLS"].includes(operation);
      local.add({ route: documentWide ? initial : startedOn ?? view.at, operation, outcome, ms, size, device, network: network() });
    }, { route });
    events = new AbortController();
    const { signal } = events;
    const listen = (name: string, f: () => void) => addEventListener(name, f, { signal });
    count("session", "start");
    early.threw = (_, promised) => count(promised ? "rejection" : "javascript", "failed");
    for (const [what, promised] of early.thrown.splice(0)) early.threw(what, promised);
    listen("offline", () => count("connection", "offline"));
    listen("online", () => count("connection", "recovered"));

    let observer: ReturnType<typeof import("./browser").watch> | undefined;
    let missing: Outcome = "unknown";
    const endView = (why: Outcome) => {
      if (observer) observer.end(why);
      else if (view.at !== "other") {
        count("readable", why);
        count("controls", why);
      }
    };
    early.mounted = () => {
      if (view.hydrated) {
        endView("cancelled");
        view.at = route();
        view.since = performance.now();
        observer?.start();
      }
      view.hydrated = true;
    };
    const finish = () => {
      if (!closed) {
        closed = true;
        try {
          endView(missing);
          if (observer) observer.finish();
          else for (const op of ["LCP", "INP", "CLS"] as const) count(op, missing);
          count("session", failed ? "failed" : usable ? "ok" : "unknown");
        } finally { detach(); }
      }
      return local.snapshot();
    };
    listen("pagehide", finish);
    window.__archeDiagnostics = { snapshot: local.snapshot, finish };
    void import("./browser").then(({ watch }) => {
      if (!closed) observer = watch(view);
    }).catch(() => { missing = "unsupported"; });
  } catch { detach(); }
}
