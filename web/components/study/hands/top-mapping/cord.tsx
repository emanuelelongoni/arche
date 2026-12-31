"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { cord, SECOND, shorter } from "./maps";
import "./mapping.css";

const [CX, CY, R] = [150, 150, 112];
const [L, W, BASE, H] = [340, 260, 262, 224];
const [TL, TW, TY, SY] = [150, 430, 322, 368];
const TURN = 2 * Math.PI;
const N = 240;

/** Two walkers on the shore, the cord between them, and the walk that lies a given part of the shorter arc on the way from the one to the other. */
export default function Cord() {
  const [i, setI] = useState(0);
  const [u, setU] = useState(36);
  const [s, setS] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  const t = u / N;
  const part = s / 20;
  const { at: B } = SECOND[i];
  const A = (v: number) => TURN * v;
  const slid = (v: number) => A(v) + part * shorter(A(v), B(v));
  const at = (w: number) => ({ cx: Math.round((CX + R * Math.cos(w)) * 10) / 10, cy: Math.round((CY - R * Math.sin(w)) * 10) / 10 });
  const [p, q, m] = [at(A(t)), at(B(t)), at(slid(t))];
  // The slid walk is drawn in pieces: a new one begins where the shorter arc changes its side.
  const jumps = (v: number, before: number) => Math.abs(shorter(A(v), B(v)) - shorter(A(before), B(before))) > 3;
  const opposite = Array.from({ length: 4 * N + 1 }, (_, k) => k / (4 * N)).some((v, k, all) => k > 0 && jumps(v, all[k - 1]));
  // Unrolled: the angle of each walk as a height, from −90° to twice round.
  const y = (w: number) => BASE - 28 - ((H - 28) * w) / (2 * TURN);
  const graph = (f: (v: number) => number, pieces = false) => {
    let d = "";
    for (let k = 0; k <= N; k++) {
      const w = f(k / N);
      d += `${k === 0 || (pieces && jumps(k / N, (k - 1) / N)) ? "M" : "L"}${(L + (W * k) / N).toFixed(1)} ${y(w).toFixed(1)}`;
    }
    return d;
  };
  const time = (v: number) => setU(clamp(Math.round(v), 0, N));
  const slide = (v: number) => setS(clamp(Math.round(v), 0, 20));
  const long = cord(A(t), B(t));
  const tie = long > 2 - 1e-12;
  return (
    <>
      <p>The first friend walks evenly once round. Choose how the second one walks. Then slide the first walk towards the second.</p>
      <Choose names={SECOND.map((w) => w.name)} at={i} on={(j) => (setI(j), setS(0))} label="The second walk" />
      <svg ref={svg} viewBox="0 0 640 396" className="art maps" role="group" aria-label="A pond with two walkers and a cord, and beside it the angles of the walks against time">
        <circle className="wash" cx={CX} cy={CY} r={R} />
        <circle className="frame" cx={CX} cy={CY} r={R} />
        <path className="line" d={`M${p.cx} ${p.cy}L${q.cx} ${q.cy}`} />
        <circle className="pt" {...p} r="8" />
        <circle className="pt pt--other" {...q} r="8" />
        {s > 0 && <circle className="hole" {...m} r="6" />}
        <path className="frame" d={`M${L} ${BASE - H}V${BASE}M${L} ${y(0)}H${L + W}M${L} ${y(TURN)}H${L + W}M${L} ${y(2 * TURN)}H${L + W}`} />
        <path className="line" style={{ stroke: "var(--canopy)" }} d={graph(A)} />
        <path className="line" style={{ stroke: "var(--other)" }} d={graph(B)} />
        {s > 0 && <path className="line dash" d={s === 20 ? graph(B) : graph(slid, true)} />}
        <path className="thin dash" d={`M${L + W * t} ${BASE - H}V${BASE}`} />
        <text x={L - 16} y={y(0) + 5}>0</text>
        <text x={L - 16} y={y(TURN) + 5}>1</text>
        <text x={L - 16} y={y(2 * TURN) + 5}>2</text>
        <path className="frame" d={`M${TL} ${TY}H${TL + TW}M${TL} ${SY}H${TL + TW}`} />
        <text x={72} y={TY + 5}>time</text>
        <text x={72} y={SY + 5}>slide</text>
        <Grip svg={svg} x={TL + TW * t} y={TY} now={u} min={0} max={N} says={`step ${u} of ${N}`} kind="b" label="The time" move={(z) => time(((z - TL) / TW) * N)} nudge={(d) => time(u + d)} />
        <Grip svg={svg} x={TL + TW * part} y={SY} now={part} min={0} max={1} says={`${dec(part)} of the arc`} kind="a" label={tie ? "The part of the chosen half of the shore" : "The part of the shorter arc"} move={(z) => slide(((z - TL) / TW) * 20)} nudge={(d) => slide(s + d)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{tie ? `The cord now has the length 2. The friends are at opposite points.${s ? ` Both arcs are equally long here. The drawing takes the one that goes ${shorter(A(t), B(t)) > 0 ? "counterclockwise" : "clockwise"} from the first friend.` : ""}` : long < 1e-12 ? "The friends are at the same point. The cord has the length 0." : dec(long) === dec(0) ? "The cord is now shorter than 0.005, but not 0." : dec(long) === "2.00" ? "The cord is now just under 2." : `The cord now has the length ${dec(long)}.`}</p>
        <p>{opposite ? (s === 20 ? "The first friend has slid the whole arc. This is the second walk, and it is unbroken. But on the way to it the slid walks jump." : s ? "At some time the friends are opposite, and there the slid walk jumps. Both arcs are then equally long, and just before and just after it is not the same one that is shorter." : "At some time during this walk the friends are at opposite points.") : s ? "The slid walk is unbroken, and it comes back to its start." : "During the whole walk the friends are never opposite."}</p>
      </div>
    </>
  );
}
