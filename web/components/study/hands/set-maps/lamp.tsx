"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { gcd, walk } from "./sets";
import { upTo } from "./maps";
import { count } from "./words";
import "./lamp.css";

const LAST = 24;
const at = (d: number) => 24 + d * 38;

/** A lamp whose colours repeat after a days and after b days: which days must look alike, and by which walk one sees it. */
export default function Lamp() {
  const [{ a, b, t }, set] = useState({ a: 4, b: 6, t: 2 });
  const put = (change: object) => set({ a, b, t, ...change });
  const g = gcd(a, b);
  const way = walk(a, b, t, LAST);
  const hops = way?.slice(1).map((q, i) => ({ p: way[i], q, size: Math.abs(q - way[i]) })) ?? [];
  const steps = (size: number, forth: boolean) => hops.filter((h) => h.size === size && h.q > h.p === forth).length;
  const told = [...new Set([a, b])].flatMap((s) => [true, false].flatMap((forth) => (steps(s, forth) ? [`${count(steps(s, forth), "step")} of ${s} ${forth ? "forwards" : "back"}`] : [])));
  return (
    <>
      <p>
        The colours repeat after <Scrub value={a} min={1} max={12} label="The colours repeat after" on={(v) => put({ a: v })} /> {a === 1 ? "day" : "days"} and also after <Scrub value={b} min={1} max={12} label="and also after" on={(v) => put({ b: v })} /> {b === 1 ? "day" : "days"}. Must day 0 and day <Scrub value={t} min={0} max={LAST} label="The day to compare with day 0" on={(v) => put({ t: v })} /> have the same colour?
      </p>
      <svg viewBox="0 0 960 250" className="art lamp" role="img" aria-label={way ? `A walk over the days ${way.join(", ")}` : "No walk"}>
        {hops.map(({ p, q, size }, i) => {
          const r = (Math.abs(q - p) * 38) / 2;
          // Steps forwards go above, steps back below.
          return <path key={i} className={size === a ? "hop" : "hop hop--b"} d={`M${at(p)} ${q > p ? 112 : 138}A${r} ${Math.min(r, 88)} 0 0 1 ${at(q)} ${q > p ? 112 : 138}`} />;
        })}
        {upTo(LAST + 1).map((d) => (
          <g key={d}>
            <circle cx={at(d)} cy={125} r={12} className={d === 0 || d === t ? "day day--free" : "day"} style={{ "--hue": 145 + ((d % g) * 360) / g } as React.CSSProperties} />
            <text x={at(d)} y={131} className="num--pale" style={{ fill: "var(--air)", fontSize: 14 }}>
              {d}
            </text>
          </g>
        ))}
      </svg>
      <div aria-live="polite" style={{ minHeight: "7.5em" }}>
        <p className="big">{way ? (t ? "Yes, they must." : "Of course: it is the same day.") : "No, they may differ."}</p>
        <p>
          {way ? (t ? `Walk from 0 to ${t}: ${told.join(", ")}. Each step keeps the colour.` : "The walk has no step at all.") : `The lamp of the picture obeys both rules, and it shines differently on day 0 and on day ${t}.`} {g === 1 ? "Whatever you do, this lamp has only one colour." : `With ${a} and ${b} there can be ${g} colours, and no more.`}
        </p>
      </div>
    </>
  );
}
