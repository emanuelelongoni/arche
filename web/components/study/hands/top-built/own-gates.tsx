"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { GATES, MAPS, bound } from "./gates";
import "./built.css";

const [W, H, MID, S] = [640, 290, 145, 100];
const X = (n: number) => 30 + n * 46;
const ALL = 13;

/** An examination of endless lists: gates of a chosen width at the first k entries or at all of them, and the reader's number t. */
export default function OwnGates() {
  const svg = useRef<SVGSVGElement>(null);
  const [[map, gate, count], pick] = useState([0, 0, 4]);
  const [t, put] = useState(0.2);
  const k = count === ALL ? Infinity : count;
  const { c } = MAPS[map];
  const { w } = GATES[gate];
  const b = bound(map, gate, k);
  const go = (v: number) => put(clamp(Math.round(v * 50) / 50, -1.3, 1.3));
  const fails = Array.from({ length: 400 }, (_, i) => i + 1).find((n) => n <= k && Math.abs(c(n) * t) >= w(n));
  const Y = (v: number) => MID - clamp(v, -1.35, 1.35) * S;
  const width = b === 0 || b === Infinity ? "" : b === 1 ? "1" : `1/${Math.round(1 / b)}`;
  return (
    <>
      <p>
        The map sends t to
      </p>
      <Choose names={MAPS.map((m) => m.name)} at={map} on={(i) => pick([i, gate, count])} label="The map" />
      <p>Entry number n may differ from 0 by less than</p>
      <Choose names={GATES.map((g) => g.name)} at={gate} on={(i) => pick([map, i, count])} label="The width of the gates" />
      <p>
        and this is asked of <Scrub value={count} min={0} max={ALL} px={18} label="How many entries are restricted" show={(v) => (v === ALL ? "all entries" : v === 0 ? "no entry" : v === 1 ? "the first entry" : `the first ${v} entries`)} on={(v) => pick([map, gate, v])} />. Pull the number t.
      </p>
      <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label="Gates, and the entries of the list">
        <path className="axis" d={`M0 ${MID}H${W}`} />
        {Array.from({ length: 12 }, (_, i) => i + 1).map((n) => (
          <g key={n}>
            {n <= k ? <path className="gate" d={`M${X(n)} 0V${Y(w(n))}M${X(n)} ${Y(-w(n))}V${MID * 2}`} /> : <path className="gate gate--open" d={`M${X(n)} 0V${MID * 2}`} />}
            <circle className={`listed${n <= k && Math.abs(c(n) * t) >= w(n) ? " listed--out" : ""}`} cx={X(n)} cy={Y(c(n) * t)} r={6} />
          </g>
        ))}
        <Grip svg={svg} x={24} y={Y(t)} now={t} min={-1.3} max={1.3} says={dec(t)} kind="b" label="The number t" move={(_, py) => go((MID - py) / S)} nudge={(d) => go(t + d / 50)} />
        <text x={24} y={Y(t) - 20} className="cap">
          t
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">{fails ? `t = ${dec(t)} fails at entry number ${fails}.` : `t = ${dec(t)} passes.`}</p>
        <p>{b === Infinity ? "Every t passes, since nothing is asked." : b === 0 ? "Only t = 0 passes. That is no open set of the line, and so the map would not be continuous if this examination were an open set." : `Exactly the t with |t| < ${width} pass, and they form an open set of the line.`}</p>
        <p>
          {k < Infinity
            ? "With finitely many gates this is so for every map with continuous entries. So these lists form an open set of the product."
            : b === 0
              ? "The product topology does not count these lists as an open set."
              : "But the lists that pass are no open set of the product, though this map does not notice it. Try the others."}
        </p>
      </div>
    </>
  );
}
