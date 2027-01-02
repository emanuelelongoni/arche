"use client";

import { useRef, useState } from "react";
import { Grip, signed } from "../kit";
import { mod, turn } from "./radical";
import "../fld-between/between.css";

const R = 100;
const f = (v: number) => (Math.abs(v) < 5e-4 ? "0" : v.toFixed(3).replace("-", "−"));

/** A number on the unit circle, its three cube roots, and their shadows, the halves of the roots of a cubic. */
export default function Shadows() {
  const svg = useRef<SVGSVGElement>(null);
  const [deg, set] = useState(75);
  const at = (d: number): [number, number] => [130 + R * turn(d)[0], 118 - R * turn(d)[1]];
  const c = 2 * turn(deg)[0];
  const roots = [0, 1, 2].map((k) => deg / 3 + 120 * k);
  const flat = deg % 180 === 0;
  return (
    <>
      <p>Drag the hollow-ringed point. The three dark points are its cube roots.</p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 260 262" className="art" style={{ maxWidth: 340 }} role="group" aria-label="A circle with a number, its three cube roots and their shadows">
          <circle cx={130} cy={118} r={R} className="btw__line" />
          <path d="M14 118H246" className="btw__axis" />
          <path d="M14 240H246" className="btw__axis" />
          {roots.map((d, k) => {
            const [x, y] = at(d);
            return (
              <g key={k}>
                <path d={`M130 118L${x} ${y}`} className="btw__curve" />
                <path d={`M${x} ${y}V240`} className="btw__dash" />
                <circle cx={x} cy={y} r={6} className="btw__root" />
                <circle cx={x} cy={240} r={5} className="btw__root" />
              </g>
            );
          })}
          <circle cx={at(deg)[0]} cy={at(deg)[1]} r={14} className="btw__open" />
          <Grip svg={svg} x={at(deg)[0]} y={at(deg)[1]} now={deg} min={0} max={359} says={`${deg} degrees`} kind="a" label="The angle of the number" move={(x, y) => set(mod(Math.round((Math.atan2(118 - y, x - 130) * 180) / Math.PI), 360))} nudge={(d) => set(mod(deg + d, 360))} />
        </svg>
        <div className="duo__say" aria-live="polite">
          <p className="big">{deg}° divided by three is {deg % 3 ? "about " : ""}{signed(Math.round((deg / 3) * 100) / 100)}°.</p>
          <p>
            <i>x</i>³ − 3<i>x</i> − 2 cos {deg}° = 0 has the roots {roots.map((d) => f(2 * turn(d)[0])).join(", ")}, rounded to three places. Here 2 cos {deg}° {Number.isInteger(+c.toFixed(9)) ? "=" : "≈"} {f(c)}.
          </p>
          <p>{flat ? "Here two roots are equal." : deg === 120 || deg === 240 ? "This is the equation of the opening." : "Each is twice the shadow of a dark point, seen from the middle."}</p>
        </div>
      </div>
      <p className="hands__acts">
        <button type="button" onClick={() => set(120)}>Show 120°</button>
      </p>
    </>
  );
}
