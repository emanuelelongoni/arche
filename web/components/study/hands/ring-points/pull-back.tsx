"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { upTo } from "../ring-quotient/integers";
import "./points.css";

const G: { name: React.ReactNode; f: (s: number) => number; zero: (s: number) => boolean }[] = [
  { name: "g(s) = s", f: (s) => s, zero: (s) => !s },
  { name: "g(s) = s²", f: (s) => s * s, zero: (s) => !s },
  { name: "g(s) = |2s − 1|", f: (s) => Math.abs(2 * s - 1), zero: (s) => s === 0.5 },
];
const [U, X0, Y0] = [24, 60, 340];
const px = (t: number) => X0 + t * U;
const py = (v: number) => Y0 - v * 300;

/** A continuous map u of the interval to itself, pulled at three places, and what the homomorphism makes of a function g. */
export default function PullBack() {
  const [u, bend] = useState([4, 16, 10]);
  const [x, to] = useState(10);
  const [at, set] = useState(2);
  const svg = useRef<SVGSVGElement>(null);
  const { f } = G[at];
  // Values of u in twentieths, at the places 0, 1/2 and 1 and straight between them.
  const go = (t: number) => (t <= 10 ? u[0] + ((u[1] - u[0]) * t) / 10 : u[1] + ((u[2] - u[1]) * (t - 10)) / 10) / 20;
  const put = (i: number, v: number) => bend(u.map((w, j) => (j === i ? clamp(Math.round(v), 0, 20) : w)));
  const s = go(x);
  const v = f(s);
  return (
    <>
      <p>
        Pull <i>u</i> at its three points, and choose a function <i>g</i>:
      </p>
      <Choose names={G.map((g) => g.name)} at={at} on={set} label="The function g" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 580 380" className="art art--square tents" role="group" aria-label={`The map u goes to ${u.map((w) => dec(w / 20)).join(", ")} at 0, one half and 1`}>
          <path d={`M${px(0)} ${py(1)}V${Y0}H${px(20)}`} className="axis" />
          <text x={px(0)} y={Y0 + 28}>
            0
          </text>
          <text x={px(20)} y={Y0 + 28}>
            1
          </text>
          <text x={px(0) - 20} y={py(1) + 6}>
            1
          </text>
          <path d={`M${px(x)} ${py(1)}V${Y0}`} className="guide" />
          <path d={"M" + upTo(201).map((k) => `${px(k / 10).toFixed(1)} ${py(f(go(k / 10))).toFixed(1)}`).join("L")} className="tents__sum" />
          <path d={`M${u.map((w, i) => `${px(10 * i)} ${py(w / 20)}`).join("L")}`} className="hop hop-b" />
          <circle cx={px(x)} cy={py(v)} r={7} className="found" />
          {u.map((w, i) => (
            <Grip key={i} svg={svg} x={px(10 * i)} y={py(w / 20)} now={w / 20} min={0} max={1} kind="b" label={`The value of u at ${["0", "one half", "1"][i]}`} move={(_, y) => put(i, (Y0 - y) / 15)} nudge={(d) => put(i, w + d)} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p>
            The thin line is <i>u</i>, the thick one is <i>g</i>(<i>u</i>(<i>t</i>)), the function that the homomorphism makes of <i>g</i>. I read it at <i>x</i> = <Scrub value={x} min={0} max={20} label="The place x" show={(w) => dec(w / 20)} on={to} />.
          </p>
          <p className="big">
            Its value there is <i>g</i>({dec(s, 3).replace(/\.?0+$/, "")}) = {dec(v, 3).replace(/\.?0+$/, "")}.
          </p>
          <p>
            {at === 0
              ? "This g gives back u itself. So the homomorphism knows the map."
              : `So the point x of the first interval goes to the point ${dec(s, 3).replace(/\.?0+$/, "")} of the second, and g is read there.`}
          </p>
        </div>
      </div>
    </>
  );
}
