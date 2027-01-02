"use client";

import { useRef, useState, type CSSProperties } from "react";
import { place } from "../kit";
import { inTheWay, one } from "./perm";
import "./solvable.css";

const W = 40;

/** The numbers up to 1000. Marked are those that allow a group that is not solvable. */
export default function Orders() {
  const [n, set] = useState(120);
  const [open, lift] = useState(false);
  const svg = useRef<SVGSVGElement>(null);
  const bad = inTheWay(n);
  const pick = (v: number) => set(Math.min(1000, Math.max(1, v)));
  return (
    <>
      <label className="gs-row">
        <span>
          <i>n</i> = {n}
        </span>
        <input type="range" min={1} max={1000} value={n} onChange={(e) => pick(+e.target.value)} />
      </label>
      <svg
        ref={svg}
        viewBox="0 0 640 400"
        className="art gs-dots"
        role="img"
        aria-label={open ? "The numbers from 1 to 1000 in rows of 40. The multiples of 60 and of 168 are marked." : "The numbers from 1 to 1000 in rows of 40."}
        onClick={(e) => {
          const p = place(svg.current!, e);
          pick(Math.floor(p.y / 16) * W + Math.floor(p.x / 16) + 1);
        }}
      >
        {one(1000).map((i) => (
          <rect key={i} x={(i % W) * 16 + 2} y={Math.floor(i / W) * 16 + 2} width={12} height={12} rx={3} data-on={(open && inTheWay(i + 1).length > 0) || undefined} />
        ))}
        <rect className="gs-here" x={((n - 1) % W) * 16 + 1} y={Math.floor((n - 1) / W) * 16 + 1} width={14} height={14} rx={3} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as CSSProperties}>
        <p className="big">{bad.length ? `Some group with ${n} elements is not solvable.` : `Every group with ${n} element${n === 1 ? "" : "s"} is solvable.`}</p>
        <p>
          {bad.length
            ? `${bad.join(" and ")} ${bad.length > 1 ? "divide" : "divides"} ${n}. ${n === bad[0] ? "There is a simple group of this size." : `Take a simple group with ${bad[0]} elements times the cyclic group with ${n / bad[0]}.`}`
            : "None of 60, 168, 360, 504 and 660 divides it."}
        </p>
      </div>
      <div className="choose">
        <button type="button" aria-pressed={open} onClick={() => lift(!open)}>
          Mark all numbers that allow a group that is not solvable
        </button>
      </div>
    </>
  );
}
