"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp } from "../numbers";
import { fields, three, unweave, weave } from "./weaving";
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
  const seg = useRef<SVGSVGElement>(null);
  const [[x, y], put] = useState([300, 142]);
  const [pulled, setPulled] = useState(false); // whether the mark was moved last, and not the point
  const go = (a: number, b: number) => {
    put([clamp(Math.round(a), 0, 999), clamp(Math.round(b), 0, 999)]);
    setPulled(false);
  };
  const pull = (v: number) => {
    put(unweave(clamp(Math.round(v), 0, 999999)));
    setPulled(true);
  };
  const t = weave(x, y);
  const at = fields(x, y);
  const full = Math.floor(+t / 1e4); // the fields that lie wholly behind the mark
  const [col, row] = [Math.floor(full / 10), full % 10];
  const colour = ({ p, q }: (typeof at)[number]) => KINDS[2 * (p.d - at[0].p.d) + (q.d - at[0].q.d)];
  const kind = `x is 0.${three(x)}, y is 0.${three(y)}, woven 0.${t}`;
  return (
    <div className="weave">
      <div className="duo">
        <svg ref={svg} viewBox="0 0 280 280" className="art art--square" role="group" aria-label="A square with a movable point">
          <rect className="weave__board" x={L} y={T} width={S} height={S} />
          {pulled && <path className="weave__full" d={`M${X(0)} ${Y(0)}V${Y(1000)}H${X(100 * col)}V${Y(100 * row)}H${X(100 * col + (row && 100))}V${Y(0)}Z`} />}
          {at.map((f) => !pulled && (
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
          <div className="duo__say" aria-live="polite" style={{ "--say": "9.2em" } as React.CSSProperties}>
            <p>
              {pulled
                ? `As much of the square is filled as of the segment: ${full} of 100 fields. Only whole fields are counted. ${full === 99 ? "Each column is filled from its foot to its top." : row === 9 ? "After the field that is being filled, one goes on at the foot of the next column." : "Each column is filled from its foot to its top."}`
                : at.length === 1
                ? "The coloured patch around the point lies in one of the hundred fields. So all its points come into one hundredth of the segment. Move it across a line."
                : `The coloured patch around the point lies in ${at.length === 2 ? "two" : "four"} fields. Its parts, each in its own colour, come into ${at.length === 2 ? "two" : "four"} different hundredths of the segment.`}
            </p>
          </div>
        </div>
      </div>
      <svg ref={seg} viewBox="0 0 640 66" className="art weave__seg" role="group" aria-label="The segment from 0 to 1, with a movable mark">
        <rect className="weave__board" x={SL} y={SY - 9} width={SEG} height={18} />
        {pulled && <rect className="weave__full" x={SL} y={SY - 9} width={6 * full} height={18} />}
        {at.map((f) => !pulled && (
          <rect key={f.at} className={colour(f)} x={SL + 6 * f.at} y={SY - 14} width={6} height={28} />
        ))}
        <path className="weave__mark" d={`M${SL + (SEG * +t) / 1e6} ${SY - 20}V${SY + 20}`} />
        <Grip svg={seg} x={SL + (SEG * +t) / 1e6} y={SY} now={+t} min={0} max={999999} says={`0.${t}`} kind="a" label="The mark on the segment" move={(a) => pull(((a - SL) / SEG) * 1e6)} nudge={(d) => pull(1e4 * (d > 0 ? Math.floor(+t / 1e4) + 1 : Math.ceil(+t / 1e4) - 1))} />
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
