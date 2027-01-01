// The only part of the diagnostics that every page carries, so it stays small: it decides whether anything is
// observed at all, keeps the first errors, and fetches the rest once the page has nothing better to do.
import type { Route } from "./aggregate";
import { drop, hold } from "./probe";

/** On this computer nothing is observed unless a tab asks for it (OBSERVABILITY.md), and nothing is ever sent. */
export const loopback = () => typeof window !== "undefined" && ["localhost", "127.0.0.1", "[::1]"].includes(location.hostname);
/** The browser says for its reader that they do not want to be counted. Then nothing is. */
export const unwilling = () => {
  try {
    const n = navigator as { globalPrivacyControl?: boolean; doNotTrack?: string | null };
    return !!n.globalPrivacyControl || n.doNotTrack === "1";
  } catch {
    return true;
  }
};

export function route(): Route {
  const path = location.pathname;
  return path === "/" ? "home" : path === "/way" ? "way" : path === "/next" ? "next" : /^\/read\/[^/]+$/.test(path) ? "reading" : "other";
}

export interface Early {
  /** Errors before the observer came: what was thrown, and whether by a promise. */
  thrown: [unknown, boolean][];
  hydrated: boolean;
  /** Set by the observer: from then on it hears of each itself. */
  threw?: (what: unknown, promised: boolean) => void;
  mounted?: () => void;
}
const early: Early = { thrown: [], hydrated: false };

/** A page stands, or another one after it (components/Counted.tsx). */
export const onMount = () => {
  try {
    if (early.mounted) early.mounted();
    else early.hydrated = true;
  } catch {}
};

export function start() {
  try {
    const here = loopback();
    if (here ? sessionStorage.getItem("arche:diagnostics") !== "local" : unwilling()) return;
    hold(route);
    let asked = false;
    const load = () => {
      if (asked) return;
      asked = true;
      void (here ? import("./client").then((m) => m.arm(early)) : import("./live").then((m) => m.watch(early))).catch(drop);
    };
    const heard = (what: unknown, promised: boolean) => {
      if (early.threw) return early.threw(what, promised);
      if (early.thrown.length < 5) early.thrown.push([what, promised]);
      // Whoever sees a broken page leaves soon.
      load();
    };
    addEventListener("error", (e) => heard(e.error, false));
    addEventListener("unhandledrejection", (e) => heard(e.reason, true));
    if (here) return load();
    const calm = () => (window.requestIdleCallback ?? setTimeout)(load, { timeout: 4000 } as never);
    if (document.readyState === "complete") calm();
    else addEventListener("load", calm, { once: true });
  } catch {
    drop();
  }
}
