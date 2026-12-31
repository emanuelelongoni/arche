"use client";

import Link from "next/link";
import { useMemo, type CSSProperties } from "react";
import type { Plate } from "../../lib/faces/data";
import { useData } from "./parts";
import "./quilt.css";

/** Ground, first colour, second colour, wash: as cloth is printed. */
const CLOTH = [
  ["#e9412a", "#fff4e2", "#141414", "#f7a08c"],
  ["#efeae0", "#141414", "#e9412a", "#f2b41b"],
  ["#1d3fbb", "#f4b7c5", "#f2b41b", "#4a6be0"],
  ["#f2b41b", "#141414", "#e9412a", "#fff0bf"],
  ["#0f4d3a", "#f2b41b", "#f4b7c5", "#2f7a5e"],
  ["#f4b7c5", "#1d3fbb", "#e9412a", "#fbe3e6"],
  ["#141414", "#efeae0", "#f2b41b", "#4b4742"],
  ["#9cc6e8", "#141414", "#e9412a", "#e6f1f8"],
  ["#7a1f3d", "#9cc6e8", "#f2b41b", "#a94566"],
];
/** None near the end: too few small ones would follow to fill the rows beside it. */
const LARGE = new Set([0, 8, 15, 24, 33, 41, 52, 61]);
const HUGE = new Set([4, 38]);
const side = (i: number) => (HUGE.has(i) ? 3 : LARGE.has(i) ? 2 : 1);

/** Which squares would stand in a last row that is not full: some small ones, from the end. */
function over(many: number, columns: number, name: number) {
  let left = Array.from({ length: many }, (_, i) => side(i) ** 2).reduce((a, b) => a + b, name) % columns;
  const out = new Set<number>();
  for (let i = many - 1; left > 0 && i >= 0; i--)
    if (side(i) === 1) {
      out.add(i);
      left--;
    }
  return out;
}

/** The figures of the library without their words. Each leads to the reading that it is from. */
export default function Quilt() {
  const plates = useData<Plate[]>("quilt");
  const cloths = useMemo(() => {
    const out: string[][] = [];
    let last: number[] = [];
    for (let i = 0; i < (plates?.length ?? 0); i++) {
      let k = (i * 4 + ((i * i) % 7)) % CLOTH.length;
      while (last.includes(k)) k = (k + 1) % CLOTH.length;
      last = [...last.slice(-3), k];
      out.push(CLOTH[k]);
    }
    return out;
  }, [plates]);
  if (!plates) return null;
  // Four columns on a phone and ten elsewhere, as in quilt.css.
  const [few, many] = [over(plates.length, 4, 0), over(plates.length, 10, 0)];
  return (
    <div className="quilt">
      {plates.map((p, i) => {
        const [ground, a, b, wash] = cloths[i];
        return (
          <Link
            key={i}
            href={`/read/${p.reading}`}
            prefetch={false}
            aria-label={p.title}
            title={p.title}
            data-side={side(i)}
            className={[few.has(i) && "not-few", many.has(i) && "not-many"].filter(Boolean).join(" ") || undefined}
            style={{ "--g": ground, "--a": a, "--b": b, "--w": wash } as CSSProperties}
          >
            <svg viewBox={p.box} aria-hidden="true" dangerouslySetInnerHTML={{ __html: p.svg }} />
          </Link>
        );
      })}
    </div>
  );
}
