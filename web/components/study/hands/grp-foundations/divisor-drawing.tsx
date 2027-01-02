"use client";

import { diagram } from "./divisors";
import { Disc, type Look } from "./parts";

const [W, H] = [340, 330];
/** The divisors of n, 1 at the bottom and n at the top. They can be touched. */
export function DivisorDrawing({ n, look, now, pick, tag, label }: { n: number; look: (d: number) => Look; now?: (d: number) => boolean; pick?: (d: number) => void; tag?: (d: number) => string; label: string }) {
  const { all, at, lines } = diagram(n, W, H);
  return (
    <svg viewBox={`-40 -24 ${W + 80} ${H + 48}`} className="art art--square elements" role={pick ? "group" : "img"} aria-label={label}>
      {lines.map(([a, b]) => (
        <path key={`${a},${b}`} className="stroke" data-look="none" style={{ strokeDasharray: "none" }} d={`M${at.get(a)!.map((v) => v.toFixed(1)).join(" ")}L${at.get(b)!.map((v) => v.toFixed(1)).join(" ")}`} />
      ))}
      {all.map((d) => (
        <Disc key={d} x={at.get(d)![0]} y={at.get(d)![1]} name={d} look={look(d)} now={now?.(d)} label={`${d}${tag?.(d) ? `, ${tag(d)}` : ""}`} pick={pick && (() => pick(d))} />
      ))}
      {tag &&
        all
          .filter((d) => tag(d))
          .map((d) => (
            <text key={d} x={at.get(d)![0] + 27} y={at.get(d)![1] - 9} style={{ fontWeight: 700 }}>
              {tag(d)}
            </text>
          ))}
    </svg>
  );
}
