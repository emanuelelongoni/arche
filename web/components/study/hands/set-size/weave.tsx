"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp } from "../numbers";
import { fields, three, weave } from "./weaving";
import "./size.css";

const S = 260;
const [L, T] = [10, 10];
const [SEG, SL, SY] = [600, 20, 24];
const X = (v: number) => L + (S * v) / 1000;
const Y = (v: number) => T + S - (S * v) / 1000;
const KINDS = ["w0", "w1", "w2", "w3"];

/** A point of the square and its place on the side: the decimals of its two numbers, woven. */
export default function Weave() {
  const svg = useRef<SVGSVGElement>(null);
  const [[x, y], put] = useState([333, 142]);
  const go = (a: number, b: number) => put([clamp(Math.round(a), 0, 999), clamp(Math.round(b), 0, 999)]);
  const t = weave(x, y);
  const at = fields(x, y);
  const colour = ({ p, q }: (typeof at)[number]) => KINDS[2 * (p.d - at[0].p.d) + (q.d - at[0].q.d)];
  const kind = `x is 0.${three(x)}, y is 0.${three(y)}, woven 0.${t}`;
  return (
    <div className="weave">
      <div className="duo">
        <svg ref={svg} viewBox="0 0 280 280" className="art art--square" role="group" aria-label="A square with a movable point">
          <rect className="weave__board" x={L} y={T} width={S} height={S} />
          {at.map((f) => (
            <rect key={f.at} className={colour(f)} x={X(f.p.from)} y={Y(f.q.to)} width={(S * (f.p.to - f.p.from)) / 1000} height={(S * (f.q.to - f.q.from)) / 1000} />
          ))}
          {Array.from({ length: 9 }, (_, i) => (
            <path key={i} className="weave__grid" d={`M${X(100 * i + 100)} ${T}V${T + S}M${L} ${Y(100 * i + 100)}H${L + S}`} />
          ))}
          <Grip svg={svg} x={X(x)} y={Y(y)} now={x} min={0} max={999} says={kind} kind="a" label="The point of the square" move={(a, b) => go(((a - L) / S) * 1000, ((T + S - b) / S) * 1000)} nudge={(d, up) => go(x + (up ? 0 : 10 * d), y + (up ? 10 * d : 0))} />
        </svg>
        <div className="weave__digits">
          <p>
            <i>x</i> = 0.<b className="w-x">{three(x)}</b>
          </p>
          <p>
            <i>y</i> = 0.<b className="w-y">{three(y)}</b>
          </p>
          <p className="weave__both">
            0.
            {[...t].map((c, i) => (
              <b key={i} className={i % 2 ? "w-y" : "w-x"}>
                {c}
              </b>
            ))}
          </p>
          <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
            <p>
              {at.length === 1
                ? "The small square around the point lies in one of the hundred fields. So all its points come into one hundredth of the segment. Move it across a line."
                : `The small square around the point lies in ${at.length === 2 ? "two" : "four"} fields. Its parts, each in its own colour, come into ${at.length === 2 ? "two" : "four"} different hundredths of the segment.`}
            </p>
          </div>
        </div>
      </div>
      <svg viewBox="0 0 640 66" className="art" role="img" aria-label={`The segment from 0 to 1, marked at 0.${t}`}>
        <rect className="weave__board" x={SL} y={SY - 9} width={SEG} height={18} />
        {at.map((f) => (
          <rect key={f.at} className={colour(f)} x={SL + 6 * f.at} y={SY - 14} width={6} height={28} />
        ))}
        <path className="weave__mark" d={`M${SL + (SEG * +t) / 1e6} ${SY - 20}V${SY + 20}`} />
        <text x={SL} y={SY + 38}>
          0
        </text>
        <text x={SL + SEG} y={SY + 38} textAnchor="end">
          1
        </text>
      </svg>
    </div>
  );
}
