"use client";

import dynamic from "next/dynamic";
import Link from "next/link";
import { useEffect, useRef, useState, type ComponentType } from "react";
import { faceOn, type FaceId } from "../../lib/faces/faces";
import { sheet } from "../../lib/sheets";
import "./face.css";

/** Only the face that is shown is fetched, code, style and data. */
const SHOWS: Record<FaceId, ComponentType> = {
  film: dynamic(() => import("./Film"), { ssr: false }),
  descent: dynamic(() => import("./Descent"), { ssr: false }),
  quilt: dynamic(() => import("./Quilt"), { ssr: false }),
  formulas: dynamic(() => import("./Formulas"), { ssr: false }),
  struck: dynamic(() => import("./Struck"), { ssr: false }),
  numbers: dynamic(() => import("./Numbers"), { ssr: false }),
  overprint: dynamic(() => import("./Overprint"), { ssr: false }),
  line: dynamic(() => import("./Line"), { ssr: false }),
  spiral: dynamic(() => import("./Spiral"), { ssr: false }),
  stripes: dynamic(() => import("./Stripes"), { ssr: false }),
  hinge: dynamic(() => import("./Hinge"), { ssr: false }),
  signs: dynamic(() => import("./Signs"), { ssr: false }),
};

/** Reference as it looks on one day, without a word above it (its name is there for whoever hears the page), and the ways from here. It stands under the page of the day and is fetched once that is there. `touch`: somebody is busy with it. */
export function Face({ date, touch }: { date: string; touch?: () => void }) {
  const { id } = faceOn(date);
  const box = useRef<HTMLElement>(null);
  const [near, come] = useState(false);
  useEffect(() => {
    const eye = new IntersectionObserver(([e]) => e.isIntersecting && come(true), { rootMargin: "100% 0px" });
    eye.observe(box.current!);
    return () => eye.disconnect();
  }, []);
  const Show = SHOWS[id];
  return (
    <section ref={box} className={`face ${sheet("face", id)}`} data-face={id} aria-labelledby="reference" onPointerDown={touch} onKeyDown={touch}>
      <h2 id="reference">Reference</h2>
      <div className="face__body">{near && <Show key={id} />}</div>
      <footer>
        <nav aria-label="From here">
          <Link href="/library" prefetch={false}>Reference</Link>
          <Link href="/map" prefetch={false}>Map</Link>
          <Link href="/way" prefetch={false}>Find your way</Link>
          <Link href="/account" prefetch={false}>Sign in</Link>
        </nav>
        <p>
          Drafts, written by AI.{" "}
          <Link href="/about" prefetch={false}>About Archē</Link>
        </p>
      </footer>
    </section>
  );
}
