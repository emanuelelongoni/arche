"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { error, waits, type Family } from "./errors";
import "./functions.css";

const FAMILIES: { name: string; key: Family; says: string }[] = [
  { name: "x(1 − x)ⁿ", key: "kept", says: "All conditions hold: these mistakes are continuous and never grow, and both ends are there. No point waits longer than until step 4, so one number serves for all." },
  { name: "tents", key: "tents", says: "At a small x the mistake grows before it shrinks. The nearer to 0 the point is, the later the tent has passed it, and there is no longest waiting time." },
  { name: "xⁿ without the end 1", key: "powers", says: "These are continuous and never grow. But the end 1 does not belong to the interval, and towards it the waiting times grow beyond every bound." },
  { name: "blocks", key: "blocks", says: "These never grow, and both ends are there. But they jump: 1 for 0 < x ≤ 1/n, and 0 elsewhere. The waiting times have no bound, and at 0 itself one does not wait at all." },
];
const [L, R, FLOOR, TOP] = [44, 440, 170, 20];
const [LOW, HIGH] = [370, 220];
const MOST = 40;
const X = (x: number) => L + x * (R - L);
const T = (w: number) => LOW - (Math.min(w, MOST + 3) / MOST) * (LOW - HIGH);

/** For each point the step from which on the mistake there stays below one tenth. */
export default function Waiting() {
  const [at, setAt] = useState(1);
  const [n, setN] = useState(3);
  const [x, setX] = useState(0.3);
  const svg = useRef<SVGSVGElement>(null);
  const { key, says } = FAMILIES[at];
  const last = key === "powers" ? 0.99 : 1;
  const here = clamp(x, 0, last);
  const put = (v: number) => setX(clamp(Math.round(v * 100) / 100, 0, last));
  const top = key === "kept" ? 0.3 : 1;
  const Y = (v: number) => FLOOR - (v / top) * (FLOOR - TOP);
  const xs = Array.from({ length: 397 }, (_, i) => i / 396).filter((v) => key !== "powers" || v < 0.9999);
  const w = waits(key, here);
  const now = error(key, n, here);
  const steps = xs.map((v) => [v, waits(key, v)] as const).filter(([v]) => v > 0);
  const curve =
    key === "blocks"
      ? `M${X(0)} ${Y(1)}H${X(1 / n).toFixed(1)}${n > 1 ? `M${X(1 / n).toFixed(1)} ${Y(0)}H${X(1)}` : ""}`
      : key === "tents"
        ? `M${X(0)} ${Y(0)}L${X(1 / n).toFixed(1)} ${Y(1)}L${X(Math.min(1, 2 / n)).toFixed(1)} ${Y(error(key, n, Math.min(1, 2 / n))).toFixed(1)}H${X(1)}`
        : `M${[...xs, ...(key === "powers" ? [1] : [])].map((v) => `${X(v).toFixed(1)} ${Y(error(key, n, v)).toFixed(1)}`).join("L")}`;
  return (
    <>
      <Choose names={FAMILIES.map((f) => f.name)} at={at} on={setAt} label="The mistakes" />
      <p>
        Step <i>n</i> = <Scrub value={n} min={1} max={40} px={9} label="The step n" on={setN} />, at the point <i>x</i> = <Scrub value={here} min={0} max={last} step={0.01} px={5} label="The point x" show={(v) => dec(v)} on={put} />.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 410" className="art art--square" role="group" aria-label={`Above, the mistakes of step ${n}. Below, the waiting time of each point, up to ${MOST}`}>
          <path className="axis" d={`M${L} ${FLOOR}H${R}M${L} ${FLOOR}V${TOP - 8}`} />
          <path className="af-goal" d={`M${L} ${Y(0.1).toFixed(1)}H${R}`} />
          <path className="af-line" d={curve} />
          {key === "blocks" && (
            <>
              <circle cx={X(0)} cy={Y(1)} r={5} className="af-open" />
              <circle cx={X(0)} cy={Y(0)} r={5} className="af-full" />
              <circle cx={X(1 / n).toFixed(1)} cy={Y(1)} r={5} className="af-full" />
              {n > 1 && <circle cx={X(1 / n).toFixed(1)} cy={Y(0)} r={5} className="af-open" />}
            </>
          )}
          {key === "powers" && <circle cx={X(1)} cy={Y(1)} r={5} className="af-open" />}
          <text x={L - 8} y={Y(0.1) + 6} className="af-right">
            0.1
          </text>
          <path className="af-wash" d={`M${X(0)} ${LOW}L${steps.map(([v, t]) => `${X(v).toFixed(1)} ${T(t).toFixed(1)}`).join("L")}L${X(steps[steps.length - 1][0]).toFixed(1)} ${LOW}Z`} />
          <path className="axis" d={`M${L} ${LOW}H${R}M${L} ${LOW}V${HIGH - 12}`} />
          {[0, 20, 40].map((t) => (
            <text key={t} x={L - 8} y={T(t) + 6} className="af-right">
              {t}
            </text>
          ))}
          <text x={X(0.5)} y={HIGH - 16}>
            waiting time
          </text>
          <text x={X(0)} y={LOW + 26}>
            0
          </text>
          <text x={X(1)} y={LOW + 26}>
            1
          </text>
          <path className="guide" d={`M${X(here).toFixed(1)} ${Y(now).toFixed(1)}V${T(w).toFixed(1)}`} />
          <circle cx={X(here).toFixed(1)} cy={T(w).toFixed(1)} r={6} className="af-full" />
          <Grip svg={svg} x={X(here)} y={Y(now)} now={here} min={0} max={last} says={dec(here)} kind="b" label="The point, on the curve of the mistakes" move={(px) => put((px - L) / (R - L))} nudge={(d) => put(here + d / 50)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">{w === 1 ? "Here one need not wait: the mistake is below 0.1 from the first step on." : `Here one waits until step ${w}.`}</p>
          <p>{w > MOST ? "This is higher than the drawing goes." : n >= w ? "In the step shown the waiting is over." : now < 0.1 - 1e-9 ? "In the step shown the mistake is small, but it will still grow." : "In the step shown the mistake is still 0.1 or more."}</p>
          <p>{says}</p>
        </div>
      </div>
    </>
  );
}
