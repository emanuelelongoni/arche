import { onCLS, onINP, onLCP } from "next/dist/compiled/web-vitals";
import { aggregate, type Outcome, type Point, type Route, type Snapshot } from "./aggregate";
import { attach, count } from "./probe";

declare global {
  interface Window {
    __archeDiagnostics?: { snapshot(): Snapshot; finish(): Snapshot };
  }
}

function route(): Route {
  const path = location.pathname;
  return path === "/" ? "home" : path === "/way" ? "way" : path === "/next" ? "next" : /^\/read\/[^/]+$/.test(path) ? "reading" : "other";
}

function network(): Point["network"] {
  if (!navigator.onLine) return "offline";
  const type = (navigator as { connection?: { effectiveType?: string } }).connection?.effectiveType;
  return type === "4g" ? "fast" : type === "3g" || type === "2g" || type === "slow-2g" ? "slow" : "unknown";
}

const safe = (f: () => void) => () => { try { f(); } catch {} };

// One candidate per document, not a histogram of intermediate values. Do not equate no interaction with fast INP.
function vitals() {
  const last = new Map<"CLS" | "INP" | "LCP", number | "unsupported">();
  const signals = [
    ["CLS", "layout-shift", onCLS], ["INP", "event", onINP], ["LCP", "largest-contentful-paint", onLCP],
  ] as const;
  for (const [name, type, observe] of signals) {
    last.set(name, "unsupported");
    safe(() => {
      if (!PerformanceObserver.supportedEntryTypes.includes(type)) return;
      if (name === "INP" && !("interactionId" in PerformanceEventTiming.prototype)) return;
      observe(({ value }) => { if (Number.isFinite(value) && value >= 0) last.set(name, value); }, { reportAllChanges: true });
      last.delete(name);
    })();
  }
  return () => {
    for (const [name] of signals) {
      const n = last.get(name);
      if (typeof n === "number") count(name, "ok", name === "CLS" ? undefined : n, name === "CLS" ? n : undefined);
      else count(name, n ?? "unknown");
    }
  };
}

// A visible piece of the page and a usable control must both be present. The planner lives in
// an open shadow root. Its loading and error messages and the Next skeleton are not a success.
function targets(at: Route) {
  switch (at) {
    case "home":
      if (document.querySelector(".front")) return [
        document.querySelector(".stage__say h1, .yours__next h2, .yours__next p"),
        document.querySelector(".stage__read, .yours__go"),
      ];
      // Signed-in home can also be the planner.
    case "way": {
      const root = Array.from(document.body.children).find((el) => el.shadowRoot?.querySelector(".way-root"))?.shadowRoot;
      const main = root?.querySelector(".way-root #main");
      return [main?.querySelector(".hero h1, .journey h1, .read h1"), main?.querySelector("a.ask, button:enabled, .reads a")];
    }
    case "next": return [document.querySelector(".desk.next p, .desk.next h2, .next__ask header"), document.querySelector(".desk.next :is(select,button):enabled")];
    case "reading": return [document.querySelector(".page--reading :is(.prose, .atom__body, .pause__ask)"), document.querySelector(".case button:enabled")];
    default: return [];
  }
}

const visible = (el: Element | null | undefined) =>
  el && !el.closest("[hidden],[inert]") && el.getClientRects().length && (!el.checkVisibility || el.checkVisibility({ visibilityProperty: true, opacityProperty: true }));

export function watch(early: { javascript: number; rejection: number; hydrated: boolean }) {
  const local = aggregate(process.env.NODE_ENV === "production" ? "built" : "dev");
  const initial = route();
  const device = innerWidth < 768 ? "small" : "large";
  let at = initial;
  let closed = false, failed = false, boundary = false;
  const stop = attach((operation, outcome, ms, size) => {
    if (outcome === "failed" && ["javascript", "rejection", "boundary"].includes(operation)) failed = true;
    const documentWide = ["session", "LCP", "INP", "CLS"].includes(operation);
    local.add({ route: documentWide ? initial : at, operation, outcome, ms, size, device, network: network() });
  });
  const events = new AbortController();
  const listen = (name: string, f: () => void) => addEventListener(name, safe(f), { signal: events.signal });
  count("session", "start");
  for (let i = 0; i < early.javascript; i++) count("javascript", "failed");
  for (let i = 0; i < early.rejection; i++) count("rejection", "failed");
  listen("error", () => count("javascript", "failed"));
  listen("unhandledrejection", () => count("rejection", "failed"));
  listen("offline", () => count("connection", "offline"));
  listen("online", () => count("connection", "recovered"));
  safe(() => {
    const nav = performance.getEntriesByType("navigation")[0] as PerformanceNavigationTiming | undefined;
    if (!navigator.onLine) count("navigation", nav?.workerStart ? "fallback" : "offline");
  })();

  // Next's built-in global error boundary replaces the document. Preserve its behaviour.
  const check = safe(() => {
    if (!boundary && document.documentElement.id === "__next_error__") {
      boundary = true;
      count("boundary", "failed");
    }
  });
  const errors = new MutationObserver(check);
  errors.observe(document.documentElement, { attributes: true, attributeFilter: ["id"] });
  errors.observe(document, { childList: true });
  check();
  const report = vitals();
  let hydrated = early.hydrated, readable = false, controls = false;
  let since = 0, timer = 0, ended = false;
  const finishRoute = (why: Outcome) => {
    clearTimeout(timer);
    if (at === "other" || ended) return;
    ended = true;
    if (!readable) count("readable", why);
    if (!controls) count("controls", why);
  };
  const sample = safe(() => {
    if (closed || ended || at === "other") return;
    const elapsed = performance.now() - since;
    if (elapsed >= 60_000) return finishRoute("timeout");
    const [text, control] = targets(at);
    if (!readable && visible(text)) {
      readable = true;
      count("readable", "ok", elapsed);
    }
    if (!controls && hydrated && visible(control)) {
      controls = true;
      count("controls", "ok", elapsed);
    }
    if (!readable || !controls) timer = window.setTimeout(sample, 100);
  });
  requestAnimationFrame(sample);
  const finish = () => {
    if (!closed) {
      closed = true;
      finishRoute("unknown");
      report();
      count("session", failed ? "failed" : controls ? "ok" : "unknown");
      errors.disconnect();
      events.abort();
      stop();
    }
    return local.snapshot();
  };
  window.__archeDiagnostics = { snapshot: local.snapshot, finish };
  listen("pagehide", finish);

  return () => {
    if (closed) return;
    if (hydrated) {
      finishRoute("cancelled");
      at = route();
      since = performance.now();
      readable = controls = ended = false;
      requestAnimationFrame(sample);
    }
    hydrated = true;
  };
}
