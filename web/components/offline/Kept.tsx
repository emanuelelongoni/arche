"use client";

import Link from "next/link";
import { useEffect, useState } from "react";

const PAGES = "arche-pages-1";
type Page = { path: string; title: string; at: number };

/** The pages kept on this device, the last opened first. */
export function Kept() {
  const [pages, set] = useState<Page[] | null>(null);
  useEffect(() => {
    void (async () => {
      if (!("caches" in window)) return set([]);
      const cache = await caches.open(PAGES);
      const found = await Promise.all(
        (await cache.keys()).map(async (k) => {
          const h = (await cache.match(k))!.headers;
          return { path: new URL(k.url).pathname, title: decodeURIComponent(h.get("x-title") ?? ""), at: Number(h.get("x-kept")) };
        }),
      );
      const words = new DOMParser();
      set(
        found
          .filter((p) => /^\/(read|guide|atom|inquiry|treatise|day|plan|drill|family|library)\//.test(p.path))
          .map((p) => ({ ...p, title: (words.parseFromString(p.title, "text/html").body.textContent ?? "").replace(/ · Archē$/, "") }))
          .sort((a, b) => b.at - a.at),
      );
    })().catch(() => set([]));
  }, []);
  return (
    <>
      {pages && !pages.length && <p>Nothing is kept on this device yet.</p>}
      {pages && pages.length > 0 && (
        <ul className="rows">
          {pages.map((p) => (
            <li key={p.path}>
              <Link href={p.path} prefetch={false}>
                {p.title || p.path}
              </Link>
            </li>
          ))}
        </ul>
      )}
    </>
  );
}
