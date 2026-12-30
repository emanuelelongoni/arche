import { onCLS, onINP, onLCP } from "next/dist/compiled/web-vitals";
import type { Outcome, Route } from "./aggregate";
import type { View } from "./client";
import { count } from "./probe";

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
      last.delete(name);
      try {
        observe(({ value }) => { if (Number.isFinite(value) && value >= 0) last.set(name, value); }, { reportAllChanges: true });
      } catch { last.set(name, "unsupported"); }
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

export function watch(view: View) {
  safe(() => {
    const nav = performance.getEntriesByType("navigation")[0] as PerformanceNavigationTiming | undefined;
    // Offline plus a worker start is only a hint. Only the test harness sees the x-kept header.
    if (!navigator.onLine) count("navigation", nav?.workerStart ? "likely-fallback" : "offline");
    else if (nav?.workerStart) count("navigation", "unknown");
  })();

  // Next's built-in global error boundary replaces the document. Preserve its behaviour.
  let errors: MutationObserver | undefined;
  let boundary = false;
  const check = safe(() => {
    if (!boundary && document.documentElement.id === "__next_error__") {
      boundary = true;
      count("boundary", "failed");
    }
  });
  const disconnect = safe(() => errors?.disconnect());
  try {
    errors = new MutationObserver(check);
    errors.observe(document.documentElement, { attributes: true, attributeFilter: ["id"] });
    errors.observe(document, { childList: true });
    check();
  } catch {
    disconnect();
    count("boundary", "unsupported");
  }
  const report = vitals();
  let readable = false, controls = false, ended = false, frame = 0, timer = 0;
  const end = (why: Outcome) => {
    if (ended || view.at === "other") return;
    ended = true;
    if (frame) cancelAnimationFrame(frame);
    clearTimeout(timer);
    if (!readable) count("readable", why);
    if (!controls) count("controls", why);
  };
  const sample = safe(() => {
    if (ended || view.at === "other") return;
    const elapsed = performance.now() - view.since;
    if (elapsed >= 60_000) return end("timeout");
    const [text, control] = targets(view.at);
    if (!readable && visible(text)) {
      readable = true;
      count("readable", "ok", elapsed);
    }
    if (!controls && view.hydrated && visible(control)) {
      controls = true;
      count("controls", "ok", elapsed);
    }
    if (!readable || !controls) timer = window.setTimeout(sample, 100);
  });
  const start = () => {
    readable = controls = ended = false;
    try { frame = requestAnimationFrame(() => { if (!ended) timer = window.setTimeout(sample, 0); }); }
    catch { end("unsupported"); }
  };
  start();
  return { start, end, finish: () => { disconnect(); report(); } };
}
