"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { FAMILIES, margin } from "./maps";
import "./mapping.css";

const [L, W, CY, H] = [60, 520, 165, 100];
const x = (u: number) => L + W * u;
const y = (v: number) => CY - H * v;

/** The greatest margin at a place that serves for the first n functions of a family. */
export default function Margin() {
  const [i, setI] = useState(0);
  const [n, setN] = useState(4);
  const [at, setAt] = useState(80);
  const [e, setE] = useState(5);
  const svg = useRef<SVGSVGElement>(null);
  const { f, most } = FAMILIES[i];
  const p = at / 100;
  const count = Math.min(n, most);
  const d = useMemo(() => margin(i, count, p, e / 10), [i, count, p, e]);
  const move = (v: number) => setAt(clamp(Math.round(v), 0, 100));
  const steps = i === 2 ? 1024 : 260;
  const shown = Array.from({ length: count }, (_, k) => k + 1).filter((k) => count <= 14 || k === count || k % Math.ceil(count / 12) === 0);
  const [from, to] = [Math.max(0, p - d), Math.min(1, p + d)];
  return (
    <>
      <p>
        Choose a place and take in more and more functions. The error is 0.<Scrub value={e} min={1} max={9} label="The error, in tenths" on={setE} />, and the first <Scrub value={count} min={1} max={most} label="How many functions" on={setN} /> functions are taken in.
      </p>
      <Choose names={FAMILIES.map((g) => g.name)} at={i} on={setI} label="The functions" />
      <svg ref={svg} viewBox="0 0 640 330" className="art maps" role="group" aria-label="Functions on the interval from 0 to 1, with a common margin around a place">
        <rect className="wash deep" x={x(from)} y={12} width={Math.max(W * (to - from), 1.5)} height={276} />
        <path className="frame" d={`M${L} 12V288M${L} ${CY}H${L + W}`} />
        {shown.map((k) => (
          <path key={k} className={k === count ? "mine" : "thin"} d={`M${Array.from({ length: steps + 1 }, (_, j) => `${x(j / steps).toFixed(1)} ${y(f(k, j / steps)).toFixed(1)}`).join("L")}`} />
        ))}
        <Grip svg={svg} x={x(p)} y={302} now={p} min={0} max={1} says={dec(p)} kind="b" label="The place" move={(q) => move(((q - L) / W) * 100)} nudge={(s) => move(at + s)} />
        <text x={L - 18} y={y(1) + 5}>1</text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "5.4em" } as React.CSSProperties}>
        <p className="big">
          {d >= 1 ? `At the place ${dec(p)} the whole interval is a common margin` : d > 0 ? `The places closer than ${dec(d, 4)} to ${dec(p)} are a common margin` : `At the place ${dec(p)} the margin is shorter than 0.0001`} for the first {count} functions.
        </p>
        <p>Does it settle when you take in more functions, or does it shrink towards 0?</p>
      </div>
    </>
  );
}
