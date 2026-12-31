"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { note, strip } from "./maps";
import "./mapping.css";

const [L, W, BASE, H] = [60, 520, 330, 300];
const x = (u: number) => L + W * u;
const y = (v: number) => BASE - H * v;

/** A list of eleven numbers, and all functions that have this list. */
export default function Notes() {
  const [list, setList] = useState([3, 4, 5, 5, 4, 3, 3, 4, 5, 6, 7]);
  const [free, setFree] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  const put = (i: number, n: number) => setList((o) => (free ? o.map((v, k) => (k === i ? clamp(n, 0, 10) : v)) : note(o, i, n)));
  const grid = Array.from({ length: 201 }, (_, k) => k / 200);
  const band = grid.map((p) => strip(list, p));
  const widest = free ? 1 : Math.max(...band.map(([lo, hi]) => hi - lo));
  const choose = (i: number) => {
    setFree(i);
    if (!i) setList((o) => note(o, 0, o[0]));
  };
  return (
    <>
      <p>Change the list by moving its marks. Shaded is where the graphs of the functions with this list can run, together with the edge of this region. At a noted place the thick mark shows which values are allowed. Its upper end is not allowed, unless the note is 10.</p>
      <Choose names={["nowhere steeper than 1", "any continuous function"]} at={free} on={choose} label="Which functions" />
      <svg ref={svg} viewBox="0 0 640 372" className="art maps" role="group" aria-label="A list of eleven numbers and the functions that belong to it">
        {Array.from({ length: 11 }, (_, i) => (
          <path key={i} className="frame" d={`M${x(i / 10)} ${y(0)}V${y(1)}M${L} ${y(i / 10)}H${L + W}`} opacity={0.6} />
        ))}
        {free ? (
          <path className="wash" d={list.map((n, i) => (i < 10 ? `M${x(i / 10)} ${y(0)}V${y(1)}H${x((i + 1) / 10)}V${y(0)}Z` : "")).join("")} />
        ) : (
          <path className="wash deep" d={`M${band.map(([lo], k) => `${x(grid[k]).toFixed(1)} ${y(lo).toFixed(1)}`).join("L")}L${band.map(([, hi], k) => `${x(grid[k]).toFixed(1)} ${y(hi).toFixed(1)}`).reverse().join("L")}Z`} />
        )}
        {list.map((n, i) => (
          <path key={i} className="mine thick" d={`M${x(i / 10)} ${y(n / 10)}V${y(Math.min(1, (n + 1) / 10)) - (n === 10 ? 2 : 0)}`} />
        ))}
        {list.map((n, i) => (
          <g key={i}>
            <text x={x(i / 10)} y={BASE + 30}>{n}</text>
            <Grip svg={svg} x={x(i / 10)} y={y(Math.min(1, (n + 0.5) / 10))} now={n} min={0} max={10} says={`${n}`} kind="a" label={`The number at the place ${i}/10`} move={(_, q) => put(i, Math.floor(((BASE - q) / H) * 10))} nudge={(d) => put(i, n + d)} />
          </g>
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.4em" } as React.CSSProperties}>
        <p className="big">{free ? "Between the noted places a function can take every value from 0 to 1." : `Two functions with this list never differ by more than ${dec(widest)}.`}</p>
        <p>{free ? "The list fixes them, up to a tenth, only at eleven places." : "Neighbouring numbers differ by at most 1. If you move one mark too far, it pulls the others along."}</p>
      </div>
    </>
  );
}
