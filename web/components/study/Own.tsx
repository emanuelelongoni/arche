"use client";

import Link from "next/link";
import { usePathname } from "next/navigation";
import { titleOf } from "../../lib/study/space";
import { blank, remove, save, useAll } from "../../lib/study/store";

const KIND: [string, string][] = [["/read/", "Reading"], ["/atom/", "Statement"], ["/inquiry/", "Inquiry"]];

/** In the header of every page: to keep the page, and the way to the desk. */
export function Own() {
  const path = usePathname();
  const papers = useAll();
  const kind = KIND.find(([p]) => path.startsWith(p))?.[1];
  const id = `kept:${path}`;
  const kept = !!papers?.some((p) => p.id === id);
  const keep = async () => {
    if (kept) return remove(id);
    const h = document.querySelector("main h1");
    await save({ ...blank(id, titleOf(h) || document.title), kind: h?.getAttribute("data-kind") ?? kind });
  };
  return (
    <div className="own">
      {kind && (
        <button type="button" aria-pressed={kept} onClick={() => void keep()} aria-label={kept ? "Kept on your desk. Press to let it go." : "Keep this on your desk"} title={kept ? "Kept" : "Keep"}>
          <svg viewBox="0 0 24 24" width="20" height="20" aria-hidden="true">
            <path d="M7 4h10v16l-5-4.2L7 20z" />
          </svg>
        </button>
      )}
      {path !== "/find" && (
        <Link href="/find" prefetch={false} aria-label="Find something in the library" title="Find">
          <svg viewBox="0 0 24 24" width="20" height="20" aria-hidden="true">
            <path d="M16.5 10.5a6 6 0 1 1-12 0a6 6 0 0 1 12 0M15 15l5 5" />
          </svg>
        </Link>
      )}
      {path !== "/desk" && (
        <Link href="/desk" prefetch={false} aria-label="Your desk" title="Your desk">
          <svg viewBox="0 0 24 24" width="21" height="21" aria-hidden="true">
            <path d="M3 9h18M5 9v10M19 9v10M13 9v5h6M7 9V6h6v3" />
          </svg>
        </Link>
      )}
    </div>
  );
}
