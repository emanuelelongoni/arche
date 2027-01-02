"use client";

import Link from "next/link";
import { useEffect, useRef } from "react";
import { VIEWS, viewNames } from "../../lib/views/types";

const PLACES = [["/map", "Map"], ...viewNames.map((v) => [`/views/${v}`, VIEWS[v].tab]), ["/library", "Reference"]];
/** The part of the picture covered by the masthead and the view links. */
export function viewTop() {
  return document.querySelector(".viewbar")?.getBoundingClientRect().bottom ?? 0;
}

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
