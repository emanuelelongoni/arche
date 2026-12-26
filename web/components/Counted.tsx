"use client";

import { Analytics } from "@vercel/analytics/next";
import { SpeedInsights } from "@vercel/speed-insights/next";

/** The address without what follows `?` or `#`: what somebody searched for is not counted. */
const bare = <T extends { url: string }>(event: T): T => ({ ...event, url: event.url.replace(/[?#].*$/, "") });

/** Vercel counts the visits and measures how fast the pages are, without cookies. */
export default function Counted() {
  return (
    <>
      <Analytics beforeSend={bare} />
      <SpeedInsights beforeSend={bare} />
    </>
  );
}
