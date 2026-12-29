"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { choose, levelled, tops, type Fn } from "./best";
import "./functions.css";

const CURVES: { name: string; f: Fn }[] = [
  { name: "√x", f: Math.sqrt },
  { name: "a corner, |x − 0.4|", f: (x) => Math.abs(x - 0.4) },
  { name: "a wave, sin 5x", f: (x) => Math.sin(5 * x) },
  { name: "growth, eˣ", f: Math.exp },
];
const DEGREES = ["a constant", "degree 1", "degree 2", "degree 3"];
const [L, R, MID, HALF] = [24, 436, 130, 84];
const FLOOR = 272;
const ON: [number, number] = [0, 1];
const LEAST = 0.02;
const X = (x: number) => L + x * (R - L);
const equal = (n: number) => Array.from({ length: n + 2 }, (_, k) => Math.round((100 * k) / (n + 1)) / 100);
/** Four decimals, or six for small numbers, rounded down for a bound from below and up for one from above. */
const places = (v: number) => (v < 0.01 ? 6 : 4);
const down = (v: number) => dec(Math.floor(v * 10 ** places(v) + 1e-6) / 10 ** places(v), places(v));
const up = (v: number) => dec(Math.ceil(v * 10 ** places(v) - 1e-6) / 10 ** places(v), places(v));

/** Errors of one size at n + 2 points: the reader moves the points to where the error is largest. */
export default function Levelling() {
  const [c, setC] = useState(0);
  const [at, setAt] = useState(equal(1));
  const svg = useRef<SVGSVGElement>(null);
  const n = at.length - 2;
  const { h, high, path, next, better } = useMemo(() => {
    const f = CURVES[c].f;
    const { h, p } = levelled(f, at);
    const e = (x: number) => f(x) - p(x);
    const all = tops(e, ON);
    const high = Math.max(1e-12, ...all.map((t) => Math.abs(t.e)));
    const path = Array.from({ length: 401 }, (_, i) => `${X(i / 400).toFixed(1)} ${(MID - (e(i / 400) / high) * HALF).toFixed(1)}`).join("L");
    const next = choose(all, at.length);
    // The bound that the new points would give is larger, by more than the calculation can blur.
    const better = next !== null && Math.abs(levelled(f, next).h) > Math.abs(h) + 1e-12;
    return { h: Math.abs(h), high, path, next, better };
  }, [c, at]);
  const done = high - h < 0.005 * high;
  const none = h < 1e-9;
  const y = (h / high) * HALF;
  const put = (i: number, x: number) => setAt((a) => a.map((t, k) => (k === i ? clamp(Math.round(x * 100) / 100, i ? a[i - 1] + LEAST : 0, i < a.length - 1 ? a[i + 1] - LEAST : 1) : t)));
  return (
    <>
      <div className="hands__acts">
        <Choose names={CURVES.map((k) => k.name)} at={c} on={setC} label="The curve" />
        <Choose names={DEGREES} at={n} on={(m) => setAt(equal(m))} label="The greatest degree" />
      </div>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 330" className="art art--square" role="group" aria-label={`The error over the interval from 0 to 1. At ${n + 2} points it has ${none ? "a size too small to show" : `about the size ${dec(h, places(h))}`}, and its greatest size is about ${dec(high, places(high))}`}>
          <rect className="af-field" x={L} y={MID - y} width={R - L} height={2 * y} />
          <path className="axis" d={`M${L} ${MID}H${R}`} />
          <path className="af-goal" d={`M${L} ${MID - HALF}H${R}M${L} ${MID + HALF}H${R}`} />
          <path className="af-line" d={`M${path}`} />
          <path className="guide" d={`M${L} ${FLOOR}H${R}${at.map((t) => `M${X(t).toFixed(1)} ${FLOOR}V${MID}`).join("")}`} />
          <text x={X(0)} y={FLOOR + 38}>
            0
          </text>
          <text x={X(1)} y={FLOOR + 38}>
            1
          </text>
          {at.map((t, i) => (
            <Grip key={i} svg={svg} x={Number(X(t).toFixed(1))} y={FLOOR} now={Math.round(t * 1000) / 1000} min={0} max={1} kind="a" label={`Point ${i + 1} of ${n + 2}`} move={(x) => put(i, (x - L) / (R - L))} nudge={(d) => put(i, t + d / 100)} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {none ? (
            <p className="big">At all your points together the error is 0, or too small to calculate here. They give no useful bound.</p>
          ) : (
            <p className="big">{done ? `The best error is about ${dec(h, places(h))}.` : `The best error lies between about ${down(h)} and about ${up(high)}.`}</p>
          )}
          <p>{none ? "Move one of the points." : done ? "The errors at your points are, as nearly as one can see, the greatest ones, and they alternate. So this polynomial is the best one, or very nearly." : "At your points the error has the size of the light band. Elsewhere it goes further, up to the dashed lines."}</p>
          <p>
            <button type="button" className="drill__link" disabled={!next || (done && !better)} onClick={() => next && setAt(next)}>
              Move the points to the tops
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
