"use client";

import { useRef } from "react";
import { Choose, Grip, kept, signed } from "../kit";
import { clamp, dec } from "../numbers";
import { pair } from "./exact";
import "./plane.css";

const own = kept({ a: 1, b: 1 });
const GIVEN = [
  { name: "1 + √2", a: 1, b: 1 },
  { name: "3 − 2√2", a: 3, b: -2 },
  { name: "7 − 5√2", a: 7, b: -5 },
  { name: "2", a: 2, b: 0 },
];
const [UX, UY, W, H] = [50, 15, 230, 230];
const N = 12;
const all = Array.from({ length: 2 * N + 1 }, (_, i) => i - N);
const POINTS = all.flatMap((a) => all.map((b) => ({ a, b, p: pair(a, b) }))).filter(({ p }) => Math.abs(p[0]) <= 4.5 && Math.abs(p[1]) <= 15);
/** The least and the greatest number that can be reached. */
const ENDS = [Math.min, Math.max].map((f) => Number(f(...POINTS.map((o) => o.p[0])).toFixed(3)));
const X = (x: number) => Math.round((W + x * UX) * 10) / 10;
const Y = (y: number) => Math.round((H - y * UY) * 10) / 10;
export const write = (a: number, b: number) => (!b ? signed(a) : `${a ? `${signed(a)} ${b < 0 ? "−" : "+"} ` : b < 0 ? "−" : ""}${Math.abs(b) === 1 ? "" : Math.abs(b)}√2`);

/** The numbers a + b√2 with integers a and b: across the number, upwards its image under √2 ↦ −√2. */
export default function TwoFaces() {
  const { a, b } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const [x, s] = pair(a, b);
  const inside = POINTS.filter((o) => o.p[0] > 0 && o.p[0] < 1);
  const has = (a: number, b: number) => POINTS.some((o) => o.a === a && o.b === b);
  const strip = x > 0 && x < 1;
  return (
    <>
      <p>
        Every dot is a number <i>a</i> + <i>b</i>√2 with integers <i>a</i> and <i>b</i>. How far it is to the right says how large it is. How high it is says how large its image <i>a</i> − <i>b</i>√2 is. Pull your number to another dot.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === a && g.b === b)} on={(i) => own.set({ a: GIVEN[i].a, b: GIVEN[i].b })} label="A number to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label="Numbers a + b√2 across, and their images upwards">
          <rect x={X(0)} y={2} width={UX} height={456} className="geo-fill" />
          <path className="axis" d="M4 230H456M230 4V456" />
          <path className="geo-line" data-is="dash" d={`M${X(-4.5)} ${Y(-4.5)}L${X(4.5)} ${Y(4.5)}`} />
          {POINTS.map((o) => (
            <circle key={`${o.a} ${o.b}`} cx={X(o.p[0])} cy={Y(o.p[1])} r={3.6} className={o.b ? "geo-tip" : "geo-point"} />
          ))}
          <text x={X(1)} y={248} className="num--goal">
            1
          </text>
          <text x={216} y={Y(10) + 6} className="num--goal">
            10
          </text>
          <Grip
            svg={svg}
            x={X(x)}
            y={Y(s)}
            now={Number(x.toFixed(3))}
            min={ENDS[0]}
            max={ENDS[1]}
            says={write(a, b)}
            kind="b"
            label="The number"
            move={(u, v) => {
              const o = POINTS.reduce((m, o) => (Math.hypot(X(o.p[0]) - u, Y(o.p[1]) - v) < Math.hypot(X(m.p[0]) - u, Y(m.p[1]) - v) ? o : m));
              own.set({ a: o.a, b: o.b });
            }}
            nudge={(d, upright) => {
              const [m, n] = upright ? [a, clamp(b + d, -N, N)] : [clamp(a + d, -N, N), b];
              if (has(m, n)) own.set({ a: m, b: n });
            }}
          />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            {write(a, b)} goes to {write(a, -b)}.
          </p>
          <p>{b ? `This is ${dec(x)}, and it goes to ${dec(s)}.` : "It stays where it is. The rational numbers are on the dashed line, where a number and its image are equal."}</p>
          <p>
            {strip
              ? `Your number lies between 0 and 1. Its image ${s > 0 && s < 1 ? "does too" : `does not: it is ${s < 0 ? "less than 0" : "greater than 1"}`}. In the drawing there are ${inside.length} dots in the green strip, and they are spread from below to above.`
              : b
                ? "The green strip holds the numbers between 0 and 1. Pull yours into it, and look how high or how low the image can be."
                : "Now take a number with a √2 in it."}
          </p>
        </div>
      </div>
    </>
  );
}
