"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { PATHS, turned, type Z } from "./half-plane";

const [CX, BASE, U] = [480, 372, 150];
const P = ([x, y]: Z) => [Number((CX + U * x).toFixed(1)), Number((BASE - U * y).toFixed(1))];
const line = (points: Z[]) => "M" + points.map((z) => P(z).join(" ")).join("L");
const TOP = 2.35;
const STEPS = Array.from({ length: 41 }, (_, i) => 0.004 + (i / 40) * 0.996);

/** A point on one of the four paths, and where the transform sends it. */
export default function FourPaths() {
  const [which, choose] = useState(0);
  const [t, go] = useState(0.4);
  const svg = useRef<SVGSVGElement>(null);
  const path = PATHS[which];
  const low = which === 3 ? 1 / TOP : which === 1 ? 1 / TOP : 0.1;
  const s = clamp(t, low, 1);
  const z = path.at(s);
  const w = turned(z);
  const to = PATHS[path.to];
  const image = STEPS.map((a) => turned(path.at(a))).filter(([, y]) => y <= TOP);
  const [[zx, zy], [wx, wy]] = [P(z), P(w)];
  const number = ([x, y]: Z) => (Math.abs(x) < 0.005 ? `${dec(y)}i` : `${dec(x)} + ${dec(y)}i`);
  const atI = s > 0.995;
  /** The parameter of the place on this path that is nearest to the hand. */
  const move = (x: number, y: number) => {
    const [a, b] = [(x - CX) / U, (BASE - y) / U];
    const r = which === 3 ? 1 / Math.max(1, b) : which === 1 ? b : (path.at(0)[0] * (path.at(0)[0] - a) + b) / 2;
    go(clamp(Math.round(r * 100) / 100, low, 1));
  };
  return (
    <>
      <p>Choose one of the four paths, and move the green point along it.</p>
      <Choose names={PATHS.map((p) => p.name)} at={which} on={choose} label="The path" />
      <svg ref={svg} viewBox="0 0 960 420" className="art" role="group" aria-label={`A point on the path ${path.name}, and its image under minus one over z`}>
        <path d="M150 372H810" className="axis" />
        {PATHS.map((p, i) => (
          <path key={i} d={i === 3 ? line([[0, 1], [0, TOP]]) : line([p.at(0), [0, 1]])} className="axis" />
        ))}
        <path d={which === 3 ? line([[0, 1], [0, TOP]]) : line([path.at(0), [0, 1]])} className="hop hop-a" style={{ strokeWidth: 3 }} />
        <path d={line(image)} className="hop hop-b" style={{ strokeWidth: 3 }} />
        {[-1, 0, 1].map((a) => (
          <text key={a} x={CX + U * a} y={398}>
            {a < 0 ? "−1" : a}
          </text>
        ))}
        <text x={CX - 20} y={BASE - U + 4} className="sym">
          i
        </text>
        <circle cx={wx} cy={wy} r={8} className="dot-b" />
        <Grip svg={svg} x={zx} y={zy} now={Number(s.toFixed(2))} says={number(z)} kind="a" label="The point z" move={move} nudge={(d) => go(clamp(Math.round((s + (which === 3 ? -d : d) / 20) * 100) / 100, low, 1))} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">
          <i>z</i> = {number(z)} goes to {number(w)}.
        </p>
        <p>
          {atI
            ? "The point i stays where it is. All four paths meet there, and so do their images."
            : which === 0 || which === 2
              ? `As z goes from ${which ? "1" : "−1"} to i, its image goes from ${which ? "−1" : "1"} to i, on an arc. The arc may be pulled straight. Then it is the path ${to.name}.`
              : `The image lies on the path ${to.name}. It runs the other way, and that is why the two have opposite signs.`}{" "}
          What stood under the integral here was {path.here}, and there it must become {to.here}, perhaps with the other sign.
        </p>
      </div>
    </>
  );
}
