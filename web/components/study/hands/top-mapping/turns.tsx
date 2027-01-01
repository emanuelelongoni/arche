"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { back, off } from "./maps";
import "./mapping.css";

const [CX, CY, R] = [170, 160, 118];
const [L, W, S] = [70, 500, 334];
const ARCS = [12, 36, 360];

/** A disc turned again and again by the same angle, and how far its mark is from the start. */
export default function Turns() {
  const [q, setQ] = useState(1);
  const [a, setA] = useState(573);
  const [n, setN] = useState(5);
  const svg = useRef<SVGSVGElement>(null);
  const arcs = ARCS[q];
  const put = (v: number) => setN(clamp(Math.round(v), 0, arcs));
  const first = back(a, arcs);
  const at = (deg: number, r: number) => [CX + r * Math.cos((deg * Math.PI) / 180), CY - r * Math.sin((deg * Math.PI) / 180)].map((v) => v.toFixed(1)).join(" ");
  const mark = (j: number) => ((a * j) % 3600) / 10;
  const width = 360 / arcs;
  const near = n > 0 && off(a, n) * arcs < 3600;
  return (
    <>
      <p>
        The angle of one turn is <Scrub value={a / 10} min={1} max={180} step={0.1} px={5} show={(v) => dec(v, 1)} label="The angle in degrees" on={(v) => setA(Math.round(v * 10))} /> degrees. Turn the disc again and again.
      </p>
      <Choose names={ARCS.map((v) => `${v} arcs of ${360 / v}°`)} at={q} on={(i) => (setQ(i), setN((v) => Math.min(v, ARCS[i])))} label="The arcs" />
      <svg ref={svg} viewBox="0 0 640 366" className="art maps" role="group" aria-label="A circle cut into arcs, with the marks after each turn">
        <circle className="frame" cx={CX} cy={CY} r={R} />
        {arcs < 100 && <path className="frame" d={Array.from({ length: arcs }, (_, j) => `M${at(j * width, R - 7)}L${at(j * width, R + 7)}`).join("")} />}
        <path className="wash deep" d={`M${CX} ${CY}L${at(-width, R)}A${R} ${R} 0 0 0 ${at(width, R)}Z`} />
        {n > 1 && <path className="line" d={Array.from({ length: n - 1 }, (_, j) => `M${at(mark(j + 1), R - 4)}L${at(mark(j + 1), R + 4)}`).join("")} />}
        <path className="mine" d={`M${CX} ${CY}L${at(0, R)}`} />
        <path className="walk" d={`M${CX} ${CY}L${at(mark(n), R)}`} />
        <text x={450} y={120} className="big">{n} {n === 1 ? "turn" : "turns"}</text>
        <text x={450} y={156}>{dec(off(a, n) / 10, 1)}° from the start</text>
        <path className="frame" d={`M${L} ${S}H${L + W}`} />
        <Grip svg={svg} x={L + (W * n) / arcs} y={S} now={n} min={0} max={arcs} says={`${n} turns`} kind="b" label="The number of turns" move={(p) => put(((p - L) / W) * arcs)} nudge={(d) => put(n + d)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.2em" } as React.CSSProperties}>
        <p className="big">{near ? `After ${n} ${n === 1 ? "turn" : "turns"} the disc is less than ${dec(width, width % 1 ? 1 : 0)}° from its start.` : `Can you bring it closer than ${width}° to its start, with at most ${arcs} turns?`}</p>
        <p>{n >= first ? `The first time was after ${first} ${first === 1 ? "turn" : "turns"}.` : n > 0 ? "It has not yet been that close." : "Now it is at its start. Turn it at least once."}</p>
      </div>
    </>
  );
}
