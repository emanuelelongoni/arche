"use client";

import { Analytics } from "@vercel/analytics/next";
import { usePathname } from "next/navigation";
import { useEffect } from "react";
import { bare } from "../lib/diagnostics/bare";
import { loopback, onMount, unwilling } from "../lib/diagnostics/start";

/** Read once: a page that began without being counted stays so. */
const counted = typeof window !== "undefined" && !loopback() && !unwilling();

/**
 * Vercel counts the visits, without cookies, and gets with them how fast a page was and what broke (lib/diagnostics/live.ts).
 * Whoever tells their browser that they do not want to be counted is not.
 */
export default function Counted() {
  const path = usePathname();
  useEffect(onMount, [path]);
  return counted ? <Analytics beforeSend={(e) => ({ ...e, url: bare(e.url) })} /> : null;
}
