"use client";

import { usePathname } from "next/navigation";
import { useEffect } from "react";

/** Starts what keeps pages for reading without a connection (public/sw.js), and has each page kept that somebody stays on. */
export function Keeper() {
  const path = usePathname();
  useEffect(() => {
    if (process.env.NODE_ENV !== "production" || !("serviceWorker" in navigator)) return;
    void navigator.serviceWorker.register("/sw.js").catch(() => {});
    // A link brings only part of a page. So the whole of it is asked for once, and not for a page that was only passed through.
    const wait = setTimeout(() => {
      if (navigator.onLine) void navigator.serviceWorker.ready.then((r) => r.active?.postMessage({ keep: path }));
    }, 6000);
    return () => clearTimeout(wait);
  }, [path]);
  return null;
}
