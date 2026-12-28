"use client";

import { useRef, useState } from "react";
import { Grip, signed } from "../kit";
import { clamp } from "../numbers";
import { spin, type Pair } from "./acts";

const [U, X0, Y0] = [22, 280, 200];
const px = (x: number) => X0 + x * U;
const py = (y: number) => Y0 - y * U;
const at = ([x, y]: Pair) => `(${signed(x)}, ${signed(y)})`;

/** The reader's own point, and the steps "add the quarter turn", up to the eighth. */
export default function Spiral() {
  const [v, to] = useState<Pair>([2, 1]);
  const svg = useRef<SVGSVGElement>(null);
  const put = (x: number, y: number) => to([clamp(Math.round(x), -2, 2), clamp(Math.round(y), -2, 2)]);
  const way = [v];
  for (let i = 0; i < 8; i++) way.push(spin(way[i]));
  return (
    <>
      <p>Pull the dark point. Each step adds its quarter turn to the point where one is.</p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 560 400" className="art art--square" role="group" aria-label={`Four steps from ${at(v)}`}>
          <path d={`M30 ${Y0}H530M${X0} 10V390`} className="axis" />
          {way.slice(0, 4).map(([x, y], i) => (
            <path key={i} d={`M${px(x)} ${py(y)}L${px(way[i + 1][0])} ${py(way[i + 1][1])}`} className="hop hop-b" />
          ))}
          {way.slice(1, 5).map(([x, y], i) => (
            <circle key={i} cx={px(x)} cy={py(y)} r={i % 2 ? 7 : 4} className={i % 2 ? "found" : "dot-b"} />
          ))}
          <Grip svg={svg} x={px(v[0])} y={py(v[1])} now={v[0]} min={-2} max={2} says={at(v)} kind="a" label="The point to begin with" move={(x, y) => put((x - X0) / U, (Y0 - y) / U)} nudge={(d, up) => put(v[0] + (up ? 0 : d), v[1] + (up ? d : 0))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p>
            After two steps from {at(v)} I am at {at(way[2])}. {v[0] || v[1] ? "This is twice the quarter turn of my point." : "Nothing moves."}
          </p>
          <p>After four steps I am at {at(way[4])}, which is −4 times my point.</p>
          <p className="big">After eight steps I am at {at(way[8])}.</p>
          <p>{v[0] || v[1] ? "This is my own point again, 16 times as far out." : "The point (0, 0) stays where it is."} The picture shows four steps.</p>
        </div>
      </div>
    </>
  );
}
