"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import "../ana-rates/rates.css";
import { LAWS, later, type LawName, type State } from "./planes";

const NAMES = Object.keys(LAWS) as LawName[];
const [WIDE, TALL, LONG, DT] = [3, 2.5, 10, 0.04];
const [CX, CY, U] = [230, 200, 68];
const X = (x: number) => CX + x * U;
const Y = (v: number) => CY - v * U;
const inside = ([x, v]: State) => Math.abs(x) <= WIDE && Math.abs(v) <= TALL;
const path = (p: State[]) => (p.length > 1 ? `M${p.map(([x, v]) => `${X(x).toFixed(1)} ${Y(v).toFixed(1)}`).join("L")}` : "");
/** The states from one on, forwards or backwards, as long as they stay in the picture. */
function run(law: LawName, s: State, d: 1 | -1) {
  const out = [s];
  for (let i = 1; i <= LONG / DT; i++) {
    const n = later(law, out[i - 1], d * DT);
    if (!inside(n)) break;
    out.push(n);
  }
  return out;
}
const quarter = (v: number, far: number) => clamp(Math.round(v * 4) / 4, -far, far);

/** The plane of places and velocities under a law of the reader's choice, with the path through one state. */
export default function OwnState() {
  const [{ law, x, v, at }, put] = useState<{ law: LawName; x: number; v: number; at: number }>({ law: "spring", x: 1, v: 1, at: 0 });
  const set = (s: Partial<{ law: LawName; x: number; v: number; at: number }>) => put((o) => ({ ...o, at: 0, ...s }));
  const svg = useRef<SVGSVGElement>(null);
  const start: State = [x, v];
  const [before, after] = [run(law, start, -1), run(law, start, 1)];
  const last = after.length - 1;
  const now = after[Math.min(last, Math.round((at / 100) * last))];
  const t = Math.min(last, Math.round((at / 100) * last)) * DT;
  const f = LAWS[law].force(now[0]);
  const still = Math.abs(now[1]) < 1e-9 && Math.abs(f) < 1e-9;
  const field: [number, number][] = [];
  for (let i = -5; i <= 5; i++) for (let j = -4; j <= 4; j++) field.push([i * 0.55, j * 0.55]);
  /** On the hilltop two paths lead to the middle for ever. */
  const nears = !still && Math.abs(now[1]) < 0.005 && Math.abs(f) < 0.005;
  const speed = Math.abs(now[1]) < 0.005 ? "is at rest for a moment" : now[1] > 0 ? "moves to the right" : "moves to the left";
  const gets = Math.abs(now[1]) < 0.005 ? (f > 0 ? "and will go to the right" : "and will go to the left") : Math.abs(f) < 0.005 ? "with a speed that does not change just now" : f * now[1] > 0 ? "and gets faster" : "and gets slower";
  const leaves = last < LONG / DT;
  return (
    <>
      <p>Choose a law, and pull the green point: to the side the place, upwards the velocity. Then let the time run. The upright line is what a photograph tells.</p>
      <Choose names={NAMES.map((n) => LAWS[n].name)} at={NAMES.indexOf(law)} on={(i) => set({ law: NAMES[i] })} label="A law of force" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 400" className="art art--square" role="group" aria-label={`The plane of states for ${LAWS[law].name}, with the path through the place ${dec(x)} and the velocity ${dec(v)}`}>
          <path className="axis" d={`M${X(-WIDE)} ${CY}H${X(WIDE)}M${CX} ${Y(TALL)}V${Y(-TALL)}`} />
          <text x={X(WIDE) - 6} y={CY - 10} className="sym">
            x
          </text>
          <text x={CX - 16} y={Y(TALL) + 14} className="sym">
            v
          </text>
          {field.map(([a, b]) => {
            const [dx, dv] = [b, LAWS[law].force(a)];
            const l = Math.hypot(dx, dv);
            if (l < 0.05) return null;
            const [ex, ey] = [(dx / l) * 9, (-dv / l) * 9];
            return <path key={`${a} ${b}`} className="axis" opacity={0.75} d={`M${(X(a) - ex).toFixed(1)} ${(Y(b) - ey).toFixed(1)}l${(2 * ex).toFixed(1)} ${(2 * ey).toFixed(1)}m${(-ex * 0.7 - ey * 0.45).toFixed(1)} ${(-ey * 0.7 + ex * 0.45).toFixed(1)}l${(ex * 0.7 + ey * 0.45).toFixed(1)} ${(ey * 0.7 - ex * 0.45).toFixed(1)}l${(-ex * 0.7 + ey * 0.45).toFixed(1)} ${(-ey * 0.7 - ex * 0.45).toFixed(1)}`} />;
          })}
          <path className="hop hop-b" d={`M${X(now[0]).toFixed(1)} ${Y(TALL)}V${Y(-TALL)}`} />
          <path className="beside" d={path([...before].reverse())} />
          <path className="law" d={path(after)} />
          <Grip svg={svg} x={X(x)} y={Y(v)} now={x} min={-WIDE} max={WIDE} says={`place ${dec(x)}, velocity ${dec(v)}`} kind="a" label="The state at the beginning" move={(a, b) => set({ x: quarter((a - CX) / U, 2.75), v: quarter((CY - b) / U, 2.25) })} nudge={(d, up) => set(up ? { x, v: quarter(v + d / 4, 2.25) } : { v, x: quarter(x + d / 4, 2.75) })} />
          <circle cx={X(now[0]).toFixed(1)} cy={Y(now[1]).toFixed(1)} r={6} className="weight" pointerEvents="none" />
        </svg>
        <div>
          <label className="zoom">
            Time
            <input type="range" min={0} max={100} value={at} aria-valuetext={`time ${dec(t, 1)}`} onChange={(e) => put((o) => ({ ...o, at: Number(e.target.value) }))} />
          </label>
          <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
            <p className="big">
              {still ? "Here nothing pulls, and nothing moves. The path is a single point." : nears ? `At the time ${dec(t, 1)} the body is very near the middle and very slow. It comes nearer and nearer and never arrives.` : `At the time ${dec(t, 1)} the body ${speed}, ${gets}.`}
            </p>
            <p>
              Its place is {dec(now[0])} and its velocity {dec(now[1])}. The photograph shows only the place. Through every other point of the upright line runs a motion that gives the same photograph.
            </p>
            <p>{!still && leaves && at === 100 ? "Here it leaves the picture." : `The law: ${LAWS[law].words}.`}</p>
          </div>
        </div>
      </div>
    </>
  );
}
