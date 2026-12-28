"use client";

import { useRef, useState } from "react";
import { Grip, signed } from "../kit";
import { clamp, dec } from "../numbers";
import "./lens.css";

const [LEFT, WIDE, ZERO, UNIT] = [40, 400, 218, 29];
const X = (t: number) => Math.round(LEFT + t * WIDE);
/** Heights are counted in fifths of a turn, from −25 to 34. */
const Y = (h: number) => Math.round((ZERO - (h * UNIT) / 5) * 10) / 10;
const H = (y: number) => ((ZERO - y) * 5) / UNIT;

/** The angle f(t) of a map of the circle that commutes with a fifth of a turn. The reader draws the first fifth, and the other four follow. Its end can only stand at a height of 1 + 5m fifths above its beginning. */
export default function Fifths() {
  const svg = useRef<SVGSVGElement>(null);
  const [{ mid, m }, put] = useState({ mid: [2, 1], m: 0 });
  const end = 1 + 5 * m;
  const first = [0, mid[0], mid[1], end];
  const piece = (j: number) => first.map((h, i) => `${X((j + i / 3) / 5)},${Y(h + j * end)}`).join(" ");
  const shift = (i: number, h: number) => put({ mid: mid.map((v, k) => (k === i ? clamp(h, -6, 12) : v)), m });
  return (
    <div className="duo">
      <svg ref={svg} viewBox="0 0 470 400" className="art art--square" role="group" aria-label="The angle of the image during one round">
        {[-4, -2, 0, 2, 4, 6].map((k) => (
          <g key={k}>
            <line x1={LEFT} x2={LEFT + WIDE} y1={Y(5 * k)} y2={Y(5 * k)} className="lift__grid" />
            <text x={LEFT - 18} y={Y(5 * k) + 5} className="skin__name">
              {signed(k)}
            </text>
          </g>
        ))}
        {[0, 1, 2, 3, 4, 5].map((k) => (
          <line key={k} x1={X(k / 5)} x2={X(k / 5)} y1={Y(34)} y2={Y(-25)} className="lift__grid" />
        ))}
        {[1, 2, 3, 4].map((j) => (
          <polyline key={j} points={piece(j)} className="lift__copy" />
        ))}
        <polyline points={piece(0)} className="lift__own" />
        {mid.map((h, i) => (
          <Grip key={i} svg={svg} x={X((i + 1) / 15)} y={Y(h)} now={h} min={-6} max={12} says={`${dec(h / 5, 1)} turns`} kind="a" label={`The angle at ${i + 1} fifteenths of the round`} move={(_, y) => shift(i, Math.round(H(y) * 2) / 2)} nudge={(d) => shift(i, h + d / 2)} />
        ))}
        <Grip svg={svg} x={X(0.2)} y={Y(end)} now={m} min={-1} max={1} says={`${dec(end / 5, 1)} turns`} kind="b" label="The angle after a fifth of the round" move={(_, y) => put({ mid, m: clamp(Math.round((H(y) - 1) / 5), -1, 1) })} nudge={(d) => put({ mid, m: clamp(m + d, -1, 1) })} />
        <text x={LEFT + WIDE / 2} y={Y(-25) + 26} className="skin__name">
          one round of z, in fifths
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="lab">after a fifth of the time: {signed(end)} {end === 1 ? "fifth" : "fifths"} of a turn</p>
        <p className="big">
          After the whole round: {signed(end)} {end === 1 ? "turn" : "turns"}.
        </p>
        <p>
          The first fifth is yours. The other four repeat it, each {end < 0 ? `${-end} fifths lower` : `${end} ${end === 1 ? "fifth" : "fifths"} higher`}.
        </p>
      </div>
    </div>
  );
}
