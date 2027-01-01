"use client";

import { signed } from "../kit";
import { WIRES } from "./seq";
import "./net.css";

const at = (v: number) => [70 + (v % 3) * 180, 40 + Math.floor(v / 3) * 160];

/** The picture of the window. `is` says how each wire is drawn, `now` the current in it, `press` makes the wires buttons. */
export default function Net({ is, now, press, says }: { is?: ("away" | "chosen" | undefined)[]; now?: (number | null)[]; press?: (i: number) => void; says: string }) {
  return (
    <svg viewBox="0 0 500 400" className="art art--square net" role={press ? "group" : "img"} aria-label={says}>
      {WIRES.map(([v, w], i) => {
        const [[a, b], [c, d]] = [at(v), at(w)];
        const line = `M${a} ${b}L${c} ${d}`;
        const k = now?.[i];
        const down = c === a;
        const [x, y] = [(a + c) / 2, (b + d) / 2];
        const art = (
          <>
            <path d={line} className="net__wire" data-is={is?.[i]} />
            {!!k && <path d="M-9 -8L9 0L-9 8Z" className="net__arrow" transform={`translate(${x} ${y}) rotate(${(down ? 90 : 0) + (k < 0 ? 180 : 0)})`} />}
            {k !== undefined && k !== null && (
              <text x={down ? x + 14 : x} y={down ? y + 6 : y - 13} data-start={down || undefined}>
                {Math.abs(k)}
              </text>
            )}
          </>
        );
        if (!press) return <g key={i}>{art}</g>;
        return (
          <g
            key={i}
            className="net__press"
            role="button"
            tabIndex={0}
            aria-pressed={is?.[i] === undefined}
            aria-label={`Wire from ${v + 1} to ${w + 1}${k === undefined || k === null ? "" : `, current ${signed(k)}`}`}
            onClick={() => press(i)}
            onKeyDown={(e) => {
              if (e.key !== "Enter" && e.key !== " ") return;
              e.preventDefault();
              press(i);
            }}
          >
            <path d={line} className="hit" />
            {art}
          </g>
        );
      })}
      {[...Array(9).keys()].map((v) => (
        <circle key={v} cx={at(v)[0]} cy={at(v)[1]} r={8} className="dot-a" />
      ))}
    </svg>
  );
}
