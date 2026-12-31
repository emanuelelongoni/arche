"use client";

import { Analytics } from "@vercel/analytics/next";
import { usePathname } from "next/navigation";
import { useEffect, useSyncExternalStore } from "react";
import { bare } from "../lib/diagnostics/bare";
import { loopback, onMount, unwilling } from "../lib/diagnostics/start";

const never = () => () => {};
const counts = () => !loopback() && !unwilling();

/**
 * Vercel counts the visits, without cookies, and gets with them how fast a page was and what broke (lib/diagnostics/live.ts).
 * Whoever tells their browser that they do not want to be counted is not.
 */
export default function Counted() {
  const path = usePathname();
  useEffect(onMount, [path]);
  // The server does not know whom it writes for, so this comes only when the page stands.
  const counted = useSyncExternalStore(never, counts, () => false);
  return counted ? <Analytics beforeSend={(e) => ({ ...e, url: bare(e.url) })} /> : null;
}
