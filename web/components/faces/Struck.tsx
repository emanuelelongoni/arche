"use client";

import Link from "next/link";
import { useEffect, useRef } from "react";
import type { FalseClaim } from "../../lib/faces/data";
import { useData } from "./parts";
import "./struck.css";

/** Sentences that sound right. Reading on strikes each one out and says why. */
export default function Struck() {
  const all = useData<FalseClaim[]>("struck");
  const box = useRef<HTMLDivElement>(null);
  useEffect(() => {
    if (!all) return;
    const claims = [...box.current!.querySelectorAll<HTMLElement>("a")];
    const still = matchMedia("(prefers-reduced-motion: reduce)");
    const follow = () => {
      const h = innerHeight;
      // At the end of the page there is no more room to read on, so the last ones are struck out by then.
      const end = 1 - (document.documentElement.scrollHeight - h - scrollY) / (h * 0.4);
      for (const a of claims) {
        const r = a.firstElementChild!.getBoundingClientRect();
        const far = still.matches ? 1 : Math.max(0, Math.min(1, Math.max(end, (h * 0.62 - r.top) / (h * 0.3 + r.height * 0.35))));
        a.style.setProperty("--struck", far.toFixed(3));
      }
    };
    follow();
    addEventListener("scroll", follow, { passive: true });
    addEventListener("resize", follow);
    still.addEventListener("change", follow);
    return () => {
      removeEventListener("scroll", follow);
      removeEventListener("resize", follow);
      still.removeEventListener("change", follow);
    };
  }, [all]);
  return (
    all && (
      <div ref={box} className="struck">
        {all.map((c) => (
          <Link key={c.id} href={`/atom/${c.id}`} prefetch={false}>
            <p>
              <span className="struck__false">False: </span>
              <s dangerouslySetInnerHTML={{ __html: c.html }} />
            </p>
            <p className="struck__why">{c.why}</p>
          </Link>
        ))}
      </div>
    )
  );
}
