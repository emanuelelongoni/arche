"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp } from "../numbers";
import { LONG, ends, tips } from "./books";
import "./series.css";

const [EDGE, U, H, T] = [420, 12, 46, 50]; // one twenty-fourth is 12 units
const BEST = [12, 6, 4, 3];
const NAMES = ["top book", "second book", "third book", "lowest book"];
const Part = ({ v }: { v: number }) => {
  let [n, d] = [v, LONG];
  for (const p of [2, 2, 2, 3]) if (n % p === 0 && d % p === 0) [n, d] = [n / p, d / p];
  return d === 1 ? <>{n}</> : <span className="fr"><sup>{n}</sup>⁄<sub>{d}</sub></span>;
};

/** The reader pushes four books over the edge, each with all that lies on it. */
export default function Pile() {
  const [d, set] = useState([8, 5, 2, 1]);
  const svg = useRef<SVGSVGElement>(null);
  const right = ends(d);
  const k = tips(d);
  const put = (i: number, v: number) => set(d.map((o, j) => (j === i ? clamp(Math.round(v), 0, 13) : o)));
  const y = (i: number) => T + i * H;
  const centre = (n: number) => right.slice(0, n).reduce((s, r) => s + r - LONG / 2, 0) / n;
  return (
    <>
      <p>Push the books by their right ends. Whatever lies on a book goes with it. Only the balance counts here.</p>
      <svg ref={svg} viewBox="0 0 960 320" className="art" role="group" aria-label="Four books on the edge of a table">
        <path className="table-top" d={`M20 ${T + 4 * H}H${EDGE}V310`} />
        <path className="guide" d={`M${EDGE} 20V${T + 4 * H}`} />
        {right.map((r, i) => (
          <rect key={i} className={i < k ? "book book-falls" : "book"} x={EDGE + (r - LONG) * U} y={y(i) + 2} width={LONG * U} height={H - 4} />
        ))}
        {k > 0 && <path className="plumb" d={`M${EDGE + centre(k) * U} ${T}V${y(k) + 14}`} />}
        {right.map((r, i) => (
          <Grip key={i} svg={svg} x={EDGE + r * U} y={y(i) + H / 2} now={d[i]} min={0} max={13} says={`${d[i]} twenty-fourths over what lies below`} kind="b" label={`The ${NAMES[i]}`} move={(x) => put(i, (x - EDGE) / U - (right[i + 1] ?? 0))} nudge={(s) => put(i, d[i] + s)} />
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p>
          The top book ends <Part v={right[0]} /> beyond the edge{right[0] > LONG ? ", so no part of it is above the table" : right[0] === LONG ? ", so it just touches the line above the edge" : ""}.
        </p>
        <p className="big">{k === 0 ? "The pile stands." : k === 1 ? "The top book is not in balance." : `The upper ${["", "", "two", "three", "four"][k]} books are not in balance.`}</p>
        <p>
          {k === 0
            ? d.every((v, i) => v === BEST[i])
              ? "No other pile of four, always one book on another, reaches so far. This is the pile of the opening."
              : "But this is not the best pile yet. There is one that reaches farther."
            : `${k === 1 ? "Its centre, the thick line through it" : "Their common centre, the thick line through them"}, lies beyond the edge of ${k === 4 ? "the table" : `the book below ${k === 1 ? "it" : "them"}`}.${k < 4 ? " Counted from the top, this is the first place where it goes wrong." : ""}`}
        </p>
      </div>
    </>
  );
}
