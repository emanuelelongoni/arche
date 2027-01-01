"use client";

import Link from "next/link";
import { useEffect, useRef } from "react";
import { VIEWS, viewNames } from "../../lib/views/types";

const PLACES = [["/map", "Map"], ...viewNames.map((v) => [`/views/${v}`, VIEWS[v].tab]), ["/library", "By name"]];
/** Where the bar has a line of its own beneath the header, and how high that is: viewbar.css. */
export const BAR_BENEATH = "(max-width: 1239px)";
export const BAR = 46;

/** The ways to look at the whole catalogue. */
export function ViewBar({ here }: { here: string }) {
  const bar = useRef<HTMLElement>(null);
  useEffect(() => {
    const b = bar.current!;
    const now = b.querySelector<HTMLElement>("[aria-current]");
    if (now) b.scrollLeft = now.offsetLeft - (b.clientWidth - now.offsetWidth) / 2;
  }, [here]);
  return (
    <nav ref={bar} className="viewbar" aria-label="Views of the catalogue">
      {PLACES.map(([href, name]) => (
        <Link key={href} href={href} prefetch={false} aria-current={href === here ? "page" : undefined}>
          {name}
        </Link>
      ))}
    </nav>
  );
}
