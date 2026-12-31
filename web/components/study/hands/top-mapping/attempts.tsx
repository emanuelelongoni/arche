"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { apart, polygon, runsOut } from "./maps";
import "./mapping.css";

const [L, W, BASE, H] = [70, 500, 262, 156];
const [S, MOST] = [330, 60];
const y = (v: number) => BASE - H * v;

/** Attempts for a bucket that fills, which jump between two solutions, and polygons for one that runs out. */
export default function Attempts() {
  const [out, setOut] = useState(0);
  const [k, setK] = useState(4);
  const svg = useRef<SVGSVGElement>(null);
  const put = (v: number) => setK(clamp(Math.round(v), 1, MOST));
  const long = out ? 2 : 1;
  const x = (t: number) => L + (W * t) / long;
  const curve = (f: (t: number) => number) => `M${Array.from({ length: 121 }, (_, j) => (long * j) / 120).map((t) => `${x(t).toFixed(1)} ${y(f(t)).toFixed(1)}`).join("L")}`;
  const even = k % 2 === 0;
  const pts = out ? polygon(k) : [];
  return (
    <>
      <p>{out ? "The bucket runs out from the height 1. The polygon keeps the speed of the beginning of each step. If it comes below 0, it stands still from the next step on." : "The bucket fills. Go through the attempts one after the other."}</p>
      <Choose names={["the bucket that fills", "the bucket that runs out"]} at={out} on={setOut} label="The law" />
      <svg ref={svg} viewBox="0 0 640 362" className="art maps" role="group" aria-label="Heights of water against time, with solutions and one attempt">
        <defs>
          <clipPath id="maps-attempts">
            <rect x={L - 8} y="4" width={W + 16} height={BASE + 34} />
          </clipPath>
        </defs>
        <path className="frame" d={`M${L} 14V${BASE}H${L + W}`} />
        <g clipPath="url(#maps-attempts)">
          {out ? <path className="thin" d={curve(runsOut)} style={{ strokeWidth: 3 }} /> : [0, 0.2, 0.4, 0.6, 0.8, 1].map((c) => <path key={c} className="thin" d={curve((t) => Math.max(0, t - c) ** 2)} />)}
          {out ? <path className="mine" d={`M${pts.map((v, j) => `${x((2 * j) / k).toFixed(1)} ${y(v).toFixed(1)}`).join("L")}`} /> : <path className="mine" d={even ? curve((t) => (t + 1 / k) ** 2) : `M${L} ${BASE}H${L + W}`} />}
        </g>
        <text x={L - 16} y={y(1) + 5}>1</text>
        <text x={L - 16} y={BASE + 5}>0</text>
        <text x={L + W + 20} y={BASE + 5}>{long}</text>
        <path className="frame" d={`M${L} ${S}H${L + W}`} />
        <Grip svg={svg} x={L + (W * (k - 1)) / (MOST - 1)} y={S} now={k} min={1} max={MOST} says={out ? `${k} steps` : `attempt ${k}`} kind="b" label={out ? "The number of steps" : "The number of the attempt"} move={(p) => put(((p - L) / W) * (MOST - 1) + 1)} nudge={(d) => put(k + d)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.2em" } as React.CSSProperties}>
        <p className="big">{out ? `With ${k} ${k === 1 ? "step" : "steps"} the polygon is at most ${dec(Math.ceil(apart(k) * 1000 - 1e-9) / 1000, 3)} away from the thin line.` : `Attempt ${k} begins at ${even ? dec(1 / k ** 2, 4) : "0"}. At the time 1 it stands at ${even ? dec((1 + 1 / k) ** 2, 3) : "0"}.`}</p>
        <p>{out ? "The thin line is the solution." : "The thin lines are solutions that begin at the height 0."}{even && !out ? " The two numbers are rounded." : ""}{out && k < 4 ? ` This polygon ends at about the height ${dec(pts[k], 2)}, below the picture.` : !out && k === 2 ? " This attempt leaves the picture at the top." : ""}</p>
      </div>
    </>
  );
}
