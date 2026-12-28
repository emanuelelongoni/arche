"use client";

import { usePathname } from "next/navigation";
import { useEffect } from "react";
import { trail } from "../../lib/study/trail";
import { everything } from "../study/parts";

/** The scripts and letters fetched so far. Those that came late are not named in the page itself. */
export const filesHere = () => performance.getEntriesByType("resource").flatMap((r) => (/\/(_next\/static|fonts)\//.test(r.name) ? [r.name] : []));
/** All the letters that a reading may need, for one that is kept without having been opened. */
export const letters = () =>
  [...document.styleSheets].flatMap((sheet) =>
    [...sheet.cssRules].flatMap((r) => {
      if (!(r instanceof CSSFontFaceRule) || !/KaTeX|Newsreader Cut/.test(r.style.getPropertyValue("font-family"))) return [];
      const file = /url\("?([^")]+\.woff2)/.exec(r.style.getPropertyValue("src"))?.[1];
      return file && !/latin-ext|vietnamese/.test(file) ? [new URL(file, sheet.href ?? location.href).href] : [];
    }),
  );
/** Whether the reader has asked the browser to spare their connection. */
const spare = () => !!(navigator as { connection?: { saveData?: boolean } }).connection?.saveData;

/** Starts what keeps pages for reading without a connection (public/sw.js), and has each page kept that somebody stays on. */
export function Keeper() {
  const path = usePathname();
  useEffect(() => {
    if (process.env.NODE_ENV !== "production" || !("serviceWorker" in navigator)) return;
    let gone = false;
    // A link brings only part of a page. So the whole of it is asked for once, and not for a page that was only passed through.
    // Nothing of this may stand in the way of the page itself, so it all begins after that time.
    const wait = setTimeout(async () => {
      await navigator.serviceWorker.register("/sw.js").catch(() => {});
      if (!navigator.onLine || spare()) return;
      // Who comes back may want to write without a connection too. Whoever looks in for the first time need not pay for that.
      if (trail().length > 1) await everything();
      const { active } = await navigator.serviceWorker.ready;
      if (!gone) active?.postMessage({ keep: path, files: filesHere() });
    }, 6000);
    return () => ((gone = true), clearTimeout(wait));
  }, [path]);
  return null;
}
