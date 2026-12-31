"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import "./coverings.css";

const WIRES = [
  { name: "two rounds, no ends", from: 0, to: 2 },
  { name: "above 0, without 0, then for ever", from: 0, to: Infinity },
  { name: "for ever in both directions", from: -Infinity, to: Infinity },
];
const [CX, RX, RY] = [320, 130, 32];
const [L, W, Y] = [80, 480, 390];
const PART = 40;
const round = (v: number) => Math.round(v * 10) / 10;
const X = (t: number) => round(CX + RX * Math.cos(2 * Math.PI * t));
const D = (t: number) => round(RY * Math.sin(2 * Math.PI * t));
const H = (t: number) => round(226 - 62 * t + D(t));
const line = (from: number, to: number, y: (t: number) => number) => `M${Array.from({ length: 121 }, (_, k) => from + ((to - from) * k) / 120).map((t) => `${X(t).toFixed(1)} ${y(t).toFixed(1)}`).join("L")}`;

/** An ant on a winding wire, and its shadow. */
export default function Ant() {
  const [i, setI] = useState(0);
  const [at, setAt] = useState(10);
  const svg = useRef<SVGSVGElement>(null);
  const move = (v: number) => setAt(clamp(Math.round(v), -PART, 2 * PART));
  const { from, to } = WIRES[i];
  const s = at / PART;
  const t = 0.5 + s;
  const falls = t <= from || t >= to;
  const seen = [Math.max(from, -0.75), Math.min(to, 2.75)];
  const ground = 338;
  return (
    <>
      <p>Each place of the slider is a new walk. The ant begins at the height ½, and its shadow goes along the ring in one direction. Choose how far, and whether forwards or backwards.</p>
      <Choose names={WIRES.map((w) => w.name)} at={i} on={setI} label="The wire" />
      <svg ref={svg} viewBox="0 0 640 420" className="art cov" role="group" aria-label="A winding wire above a ring, with an ant and its shadow">
        <path className="thin" d={line(0, 1, (u) => ground + D(u))} />
        <path className="wire" d={line(seen[0], seen[1], H)} />
        {from === 0 && <circle className="open" cx={X(0)} cy={H(0)} r="5" />}
        {to === 2 && <circle className="open" cx={X(2)} cy={H(2)} r="5" />}
        {!falls && <path className="way" d={line(0.5, t, H)} />}
        {!falls && <path className="drop" d={`M${X(t)} ${H(t)}V${ground + D(t)}`} />}
        <circle className="shadow" cx={X(t)} cy={ground + D(t)} r="7" />
        {!falls && <circle className="mine" cx={X(t)} cy={H(t)} r="8" />}
        <path className="guide" d={`M${L} ${Y}H${L + W}`} />
        <Grip svg={svg} x={L + (W * (at + PART)) / (3 * PART)} y={Y} now={s} min={-1} max={2} says={`${dec(s)} rounds`} kind="b" label="The way of the shadow" move={(x) => move(((x - L) * 3 * PART) / W - PART)} nudge={(d) => move(at + d)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.2em" } as React.CSSProperties}>
        <p className="big">{falls ? "The ant has fallen off." : `The shadow has made ${dec(s)} rounds. The ant is at the height ${dec(t)}.`}</p>
        <p>{falls ? `It would have to be at the height ${dec(t)}, and the wire has no point there.` : i === 2 ? "On this wire the ant can always follow." : i === 1 ? "Upwards nothing can go wrong. Try backwards." : "Near each of its points this wire looks like the one without ends."}</p>
      </div>
    </>
  );
}
