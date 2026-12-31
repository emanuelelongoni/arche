"use client";

import { PrefetchKind } from "next/dist/client/components/router-reducer/router-reducer-types";
import { useRouter } from "next/navigation";
import { useEffect } from "react";
import { besides } from "./Sheet";

/** Pages that only show something. Nothing else may be asked for before it is wanted. */
const SHOWS = /^\/(?:atom|read|inquiry|family|treatise|subject|arc|atlas|library|techniques|false|map|way|guide)(?:\/|$)/;
/** Long enough for a pointer that only passes over a link. */
const MEANT = 70;

/**
 * Whether Next.js opens this link without loading a new document. It leaves no mark on the element, so this looks for
 * the handler that React keeps there. Where that ever fails, a link counts as an ordinary one, and only the head start is lost.
 */
function routed(a: HTMLAnchorElement): boolean {
  const key = Object.keys(a).find((k) => k.startsWith("__reactProps$"));
  return !!key && typeof (a as unknown as Record<string, { onClick?: unknown }>)[key]?.onClick === "function";
}

const asked = new Set<string>();
/** Has the browser fetch a whole document. Safari and Firefox do not know this, and then nothing is fetched. */
function wholePage(address: string) {
  if (asked.has(address) || !HTMLScriptElement.supports?.("speculationrules")) return;
  asked.add(address);
  const rule = document.createElement("script");
  rule.type = "speculationrules";
  rule.textContent = JSON.stringify({ prefetch: [{ urls: [address], eagerness: "immediate" }] });
  document.head.append(rule);
}

/** Fetches the page behind a link while the pointer rests on it, so that it is there at the click. A finger does not rest: it scrolls or presses. */
export function Ahead() {
  const router = useRouter();
  useEffect(() => {
    if ((navigator as { connection?: { saveData?: boolean } }).connection?.saveData) return;
    let wait = 0;
    let at: Element | null = null;
    const over = (e: PointerEvent) => {
      const a = e.composedPath().find((x) => x instanceof HTMLAnchorElement) ?? null;
      if (a === at) return;
      at = a as Element | null;
      clearTimeout(wait);
      if (e.pointerType === "touch") return;
      // What opens beside the text is fetched by Sheet.tsx.
      if (!(a instanceof HTMLAnchorElement) || a.origin !== location.origin || a.pathname === location.pathname || !SHOWS.test(a.pathname) || besides(a)) return;
      wait = window.setTimeout(() => (routed(a) ? router.prefetch(a.pathname + a.search, { kind: PrefetchKind.FULL }) : wholePage(a.pathname + a.search)), MEANT);
    };
    document.addEventListener("pointerover", over, { passive: true });
    return () => {
      clearTimeout(wait);
      document.removeEventListener("pointerover", over);
    };
  }, [router]);
  return null;
}
