"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { answer, peak } from "./pushes";
import "./rates.css";

const GIVEN = [
  { name: "slowly", r: 0.2 },
  { name: "in its own rhythm", r: 1 },
  { name: "twice as fast", r: 2 },
];
const [L, U, FLOOR, TOP] = [30, 170, 300, 24];
const X = (r: number) => L + r * U;
/** The height goes by the root, so that small and large widths can both be seen. */
const Y = (w: number) => FLOOR - Math.sqrt(w / 10) * (FLOOR - TOP);
const [FAR, SLOW] = [2.4, 0.05];
const [WL, WW, MID] = [22, 420, 95];

/** A push in one wave with friction: how wide the swing is that remains, and how late. */
export default function OwnPush() {
  const [{ r, c }, put] = useState({ r: 0.9, c: 0.1 });
  const svg = useRef<SVGSVGElement>(null);
  const setR = (v: number) => put({ r: clamp(Math.round(v * 20) / 20, SLOW, FAR), c });
  const { wide, late } = answer(r, c);
  const top = peak(c);
  const curve = Array.from({ length: 241 }, (_, i) => (i * FAR) / 240).map((x) => `${X(x).toFixed(1)} ${Y(answer(x, c).wide).toFixed(1)}`);
  /** Two full turns of the push, and the swing with its own height. */
  const wave = (h: number, d: number) => Array.from({ length: 121 }, (_, i) => (i * 2) / 120).map((t) => `${(WL + (t / 2) * WW).toFixed(1)} ${(MID - h * Math.cos(2 * Math.PI * (t - d))).toFixed(1)}`).join("L");
  const says = Math.abs(r - 1) < 1e-9 ? "The swing is late by exactly a quarter of a turn. So the push always acts in the direction of the motion." : late < 0.05 ? "The thing nearly goes along with the push." : late > 0.45 ? "The thing nearly goes against the push." : r < 1 ? "It is late by less than a quarter of a turn." : "It is late by more than a quarter of a turn.";
  return (
    <>
      <p>
        Pull the point along the curve: to the right the rhythm of the push, measured in the thing&rsquo;s own rhythm. The friction c is <Scrub value={c} min={0.05} max={1} step={0.05} px={12} label="The friction c in units of ω₀" show={(v) => dec(v)} on={(v) => put({ r, c: Math.round(v * 20) / 20 })} /> times ω₀.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.r === r)} on={(i) => put({ r: GIVEN[i].r, c })} label="A rhythm to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 350" className="art art--square" role="group" aria-label="The width of the swing that remains, for each rhythm of the push">
          <path className="axis" d={`M${X(0)} ${FLOOR}H${X(FAR) + 12}`} />
          <path className="guide" d={`M${X(0)} ${Y(1).toFixed(1)}H${X(FAR)}M${X(1)} ${TOP}V${FLOOR}`} />
          <text x={X(1)} y={FLOOR + 30}>
            own rhythm
          </text>
          <text x={X(FAR)} y={Y(1) - 8} style={{ textAnchor: "end" }}>
            1
          </text>
          <path className="law" d={`M${curve.join("L")}`} />
          <Grip svg={svg} x={Number(X(r).toFixed(1))} y={Number(Y(wide).toFixed(1))} now={r} min={SLOW} max={FAR} says={`${dec(r)} times the thing's own rhythm`} kind="a" label="The rhythm of the push" move={(x) => setR((x - L) / U)} nudge={(d) => setR(r + d / 20)} />
        </svg>
        <div>
          <svg viewBox="0 0 460 190" className="art" role="img" aria-label={`The push and the swing over two turns of the push. The swing is late by ${dec(late)} of a turn.`}>
            <path className="guide" d={`M${WL} ${MID}H${WL + WW}`} />
            <path className="beside beside--broken" d={`M${wave(60, 0)}`} />
            <path className="law" d={`M${wave(Math.min(82, 82 * Math.sqrt(wide / 10)), late)}`} />
          </svg>
          <p className="lab">dashed: the push, line: the swing (its height by the root)</p>
          <div className="duo__say" aria-live="polite" style={{ "--say": "12.5em" } as React.CSSProperties}>
            <p className="big">
              The swing goes {dec(wide)} times as far to each side as an equally strong constant push would hold the thing.
            </p>
            <p>{says}</p>
            <p>{top === null ? "With so much friction there is no peak. The faster the push, the narrower the swing." : `The peak lies at ${dec(top)} times its own rhythm, with a width of ${dec(answer(top, c).wide)}.`}</p>
          </div>
        </div>
      </div>
    </>
  );
}
