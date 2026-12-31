"use client";

import { PrefetchKind } from "next/dist/client/components/router-reducer/router-reducer-types";
import { useRouter } from "next/navigation";
import { useEffect } from "react";
import { besides } from "./Sheet";

/** Pages that only show something. Nothing else may be asked for before it is wanted. */
const SHOWS = /^\/(?:atom|read|inquiry|family|treatise|subject|arc|atlas|library|techniques|map|way|guide)(?:\/|$)/;
/** Long enough for a pointer that only passes over a link. */
const MEANT = 70;

/** Fetches the page behind a link while the pointer rests on it, so that it is there at the click. */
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
      // What opens beside the text is fetched by Sheet.tsx.
      if (!(a instanceof HTMLAnchorElement) || a.origin !== location.origin || a.pathname === location.pathname || !SHOWS.test(a.pathname) || besides(a)) return;
      wait = window.setTimeout(() => router.prefetch(a.pathname + a.search, { kind: PrefetchKind.FULL }), e.pointerType === "mouse" ? MEANT : 0);
    };
    document.addEventListener("pointerover", over, { passive: true });
    return () => {
      clearTimeout(wait);
      document.removeEventListener("pointerover", over);
    };
  }, [router]);
  return null;
}
