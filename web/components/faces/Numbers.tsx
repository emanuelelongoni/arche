"use client";

import Link from "next/link";
import { useEffect, useRef, useState, type CSSProperties } from "react";
import type { Counted } from "../../lib/faces/data";
import { useData } from "./parts";
import "./numbers.css";

/** It opens at seventeen, which has a polygon, a plane and a party to its name. */
const FIRST = 17;

/** One numeral as large as the sheet, the titles that speak of it, and all the others to go to. */
export default function Numbers() {
  const all = useData<Counted[]>("numbers");
  const [now, set] = useState<{ i: number; way: "up" | "down" | "" } | null>(null);
  const row = useRef<HTMLDivElement>(null);
  const i = now?.i ?? Math.max(0, all?.findIndex((c) => c.n === FIRST) ?? 0);
  // On a phone the numbers are one row that scrolls: the one that is shown stays in its middle.
  useEffect(() => {
    const one = row.current?.children[i] as HTMLElement | undefined;
    if (one) row.current!.scrollLeft = one.offsetLeft - (row.current!.clientWidth - one.offsetWidth) / 2;
  }, [all, i]);
  if (!all?.length) return null;
  const go = (to: number) => {
    const next = (to + all.length) % all.length;
    if (next !== i) set({ i: next, way: to > i ? "up" : "down" });
  };
  const { n, of } = all[i];
  return (
    <div
      className="numbers"
      onKeyDown={(e) => {
        const by = { ArrowRight: 1, ArrowLeft: -1 }[e.key];
        if (!by || e.altKey || e.ctrlKey || e.metaKey) return;
        e.preventDefault();
        go(i + by);
      }}
    >
      <button type="button" className="numbers__one" style={{ "--digits": String(n).length } as CSSProperties} onClick={() => go(i + 1)} aria-label={`${n}. To the next number`}>
        <span key={n} data-way={now?.way || undefined}>
          {n}
        </span>
      </button>
      <div ref={row} className="numbers__all" role="group" aria-label="Numbers">
        {all.map((c, k) => (
          <button key={c.n} type="button" aria-current={k === i || undefined} onClick={() => go(k)}>
            {c.n}
          </button>
        ))}
      </div>
      <ul aria-live="polite">
        {of.map((e) => (
          <li key={e.id}>
            <Link href={`/atom/${e.id}`} prefetch={false}>
              {e.title}
            </Link>
          </li>
        ))}
      </ul>
    </div>
  );
}
