"use client";

import { usePathname } from "next/navigation";
import { useEffect } from "react";
import { loopback, onMount } from "../lib/diagnostics/client";
import { Analytics } from "@vercel/analytics/next";
import { SpeedInsights } from "@vercel/speed-insights/next";

/** The address without what follows `?` or `#`: what somebody searched for is not counted. */
const bare = <T extends { url: string }>(event: T): T => ({ ...event, url: event.url.replace(/[?#].*$/, "") });

function Here() {
  const path = usePathname();
  useEffect(onMount, [path]);
  return null;
}

/** Vercel counts the visits and measures how fast the pages are, without cookies. */
export default function Counted() {
  if (loopback()) return <Here />;
  return (
    <>
      <Analytics beforeSend={bare} />
      <SpeedInsights beforeSend={bare} />
    </>
  );
}
