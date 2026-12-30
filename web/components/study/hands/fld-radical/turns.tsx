"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { minus, over, plus, times, turn, type C } from "./radical";
import "../fld-between/between.css";

const ONE: C = [1, 0];
const W = turn(120);
const W2 = turn(240);
export const step = (x: C) => over(ONE, minus(ONE, x));
export const right = (x: C) => over(plus(x, W), plus(x, W2));
const px = (z: C, k: number): C => [Math.round((110 + k * z[0]) * 100) / 100, Math.round((110 - k * z[1]) * 100) / 100];
const say = (z: C) => `${z[0].toFixed(2).replace("-", "−")}${Math.abs(z[1]) < 0.005 ? "" : `${z[1] < 0 ? " − " : " + "}${Math.abs(z[1]).toFixed(2)}i`}`;

/** The map x ↦ 1/(1 − x) three times, and the same three numbers after the change of the variable that makes it a turn. */
export default function Turns() {
  const svg = useRef<SVGSVGElement>(null);
  const [x, put] = useState<C>([1.2, 1.4]);
  const three = [x, step(x), step(step(x))];
  const c = three.map(right);
  const far = Math.hypot(...c[0]);
  const set = (z: C) => {
    const to: C = [Math.max(-2.5, Math.min(2.5, z[0])), Math.max(-2.5, Math.min(2.5, z[1]))];
    const near = (w: C) => Math.hypot(to[0] - w[0], to[1] - w[1]) < 0.12;
    if (!near([0, 0]) && !near(ONE) && !near([0.5, Math.sqrt(3) / 2])) put(to);
  };
  const [u, v] = px(x, 40);
  const ring = (z: C[], k: number) => `M${z.map((w) => px(w, k).join(" ")).join("L")}Z`;
  return (
    <>
      <p>Drag the large point, a complex number x. It is number 1. Number 2 is 1/(1 − x), number 3 is 1 − 1/x, and then one is back at number 1.</p>
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 220 220" className="art" style={{ maxWidth: 300 }} role="group" aria-label="The three numbers">
          <path d="M4 110H216M110 4V216" className="btw__axis" />
          <svg x={0} y={0} width={220} height={220} viewBox="0 0 220 220" className="btw__clip">
            <path d={ring(three, 40)} className="btw__dash" />
            {three.slice(1).map((z, i) => <circle key={i} cx={px(z, 40)[0]} cy={px(z, 40)[1]} r={6} className="btw__open" />)}
            {three.map((z, i) => <text key={`n${i}`} x={px(z, 40)[0] + 13} y={px(z, 40)[1] - 9} className="btw__no">{i + 1}</text>)}
          </svg>
          <Grip svg={svg} x={u} y={v} now={Math.round(x[0] * 10) / 10} min={-2.5} max={2.5} says={say(x)} kind="a" label="The number x" move={(a, b) => set([(a - 110) / 40, (110 - b) / 40])} nudge={(d, up) => set(up ? [x[0], x[1] + d / 10] : [x[0] + d / 10, x[1]])} />
        </svg>
        <svg viewBox="0 0 220 220" className="art" style={{ maxWidth: 300 }} role="img" aria-label="The values of c for the three numbers, a triangle with equal sides around 0">
          <path d="M4 110H216M110 4V216" className="btw__axis" />
          <path d={ring(c, far ? 85 / far : 1)} className="btw__dash" />
          {c.map((z, i) => <circle key={i} cx={px(z, far ? 85 / far : 1)[0]} cy={px(z, far ? 85 / far : 1)[1]} r={i ? 6 : 9} className={i ? "btw__open" : "btw__root"} />)}
          {c.map((z, i) => <text key={`n${i}`} x={px(z, far ? 98 / far : 1)[0] + (z[0] < 0 ? -6 : 6)} y={px(z, far ? 98 / far : 1)[1] + 5} className="btw__no">{i + 1}</text>)}
        </svg>
      </div>
      <div aria-live="polite">
        <p className="big">{three.map(say).join(", ")}</p>
        <p>On the left the three numbers. On the right c = (x + ω)/(x + ω²) for each of them, drawn so that the triangle always has the same size. There the map is a turn by a third of a circle, always with the clock. Near ½ − 0.87i the three numbers come together: the map leaves this number where it is.</p>
      </div>
    </>
  );
}
