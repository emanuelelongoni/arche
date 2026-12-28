"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import "../ana-rates/rates.css";
import { hill, reach, summits, time } from "./hills";

const GIVEN = [
  { name: "one summit", y: [3.5, 0.75, 1, 2, 1, 0.75, 3.5], x: 1 },
  { name: "a bowl", y: [3.5, 1.5, 0.5, 0.25, 0.5, 1.5, 3.5], x: 2 },
  { name: "two summits", y: [3.5, 0.5, 2, 0.75, 2.5, 0.5, 3.5], x: 3 },
  { name: "only downhill", y: [3.5, 3, 2.5, 2, 1.5, 1, 0.5], x: 2 },
];
const [L, U, FLOOR, T] = [38, 64, 310, 70];
const X = (x: number) => L + x * U;
const Y = (v: number) => FLOOR - v * T;
const HIGH = 4;

/** A hill of the reader's, a line at the height of the energy, and what a body with this energy does. */
export default function OwnHill() {
  const [{ y, x, line, exact }, put] = useState<{ y: number[]; x: number; line: number; exact: number | null }>({ y: GIVEN[0].y, x: GIVEN[0].x, line: 1.75, exact: null });
  const set = (s: Partial<{ y: number[]; x: number; line: number; exact: number | null }>) => put((o) => ({ ...o, ...s }));
  const svg = useRef<SVGSVGElement>(null);
  const h = useMemo(() => hill(y), [y]);
  const tops = useMemo(() => summits(h).filter((s) => h.v(s) < HIGH && h.v(s) > 0), [h]);
  const E = exact !== null && tops[exact] !== undefined ? h.v(tops[exact]) : line;
  const here = h.v(x);
  const can = here < E - 1e-9;
  const [left, right] = can ? [reach(h, E, x, -1), reach(h, E, x, 1)] : [null, null];
  const curve = Array.from({ length: 241 }, (_, i) => (i * h.end) / 240);
  const ground = curve.map((s) => `${X(s).toFixed(1)} ${Y(h.v(s)).toFixed(1)}`).join("L");
  const between = left && right ? [left.at, ...curve.filter((s) => s > left.at && s < right.at), right.at] : [];
  const setLine = (v: number) => set({ line: clamp(Math.round(v * 20) / 20, 0.1, HIGH), exact: null });
  const lift = (i: number, v: number) => set({ y: y.map((w, k) => (k === i ? clamp(Math.round(v * 4) / 4, 0, 3.75) : w)), exact: null });
  let big = "";
  let more = "";
  if (Math.abs(here - E) <= 1e-9) {
    const level = Math.abs(h.slope(x)) < 1e-6;
    big = level ? "It lies still, and it has always been here." : "It is at rest for a moment, and then goes downhill.";
    more = level ? "The hill is level here, and there is no energy to spare." : "This is a place where it turns.";
  } else if (!left || !right) {
    big = "The body cannot be here with this energy.";
    more = "The hill is higher than the line at this place. Raise the line, or begin somewhere else.";
  } else {
    const ends = [left, right];
    const summit = ends.filter((e) => e.kind === "summit" || e.kind === "level").length;
    const turn = ends.filter((e) => e.kind === "turn").length;
    if (turn === 2) {
      const once = time(h, E, left.at, right.at);
      big = `It runs to and fro between ${dec(left.at)} and ${dec(right.at)}.`;
      more = `One full turn takes the time ${dec(2 * once)}.`;
      const near = tops.find((s) => s > left.at && s < right.at && E - h.v(s) < 0.06);
      const under = tops.some((s) => (Math.abs(s - left.at) < 0.45 || Math.abs(s - right.at) < 0.45) && h.v(s) > E && h.v(s) - E < 0.06);
      if (near !== undefined) more += " It passes a summit with hardly anything to spare, and there it lingers.";
      else if (under) more += " It turns just below a summit, and there it lingers.";
    } else if (summit === 2) {
      big = "It approaches one of two level places and never arrives.";
      more = "Which one depends on the direction in which it starts.";
    } else if (summit === 1) {
      const [s, o] = left.kind === "summit" || left.kind === "level" ? [left, right] : [right, left];
      big = `It comes nearer and nearer to the ${s.kind === "summit" ? "summit" : "level place"} at ${dec(s.at)} and never arrives.`;
      more = o.kind === "turn" ? `If it starts the other way, it first turns at ${dec(o.at)}.` : "If it starts the other way, it leaves the picture.";
    } else if (turn === 1) {
      const s = left.kind === "turn" ? left : right;
      big = "It leaves the picture and does not come back, as far as one can see here.";
      more = `If it starts towards ${dec(s.at)}, it turns there first.`;
    } else {
      big = "Nothing in the picture stops it.";
      more = "The line lies above the hill everywhere.";
    }
  }
  return (
    <>
      <p>Draw a hill with the green points, choose where the body is, and pull the line to the height of its energy. The mass is 1.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.y.every((v, i) => v === y[i]))} on={(i) => set({ y: GIVEN[i].y, x: GIVEN[i].x, exact: null })} label="A hill to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 370" className="art art--square" role="group" aria-label={`A hill, and a line at the height ${dec(E)}`}>
          {between.length > 1 && <path className="under" d={`M${X(left!.at).toFixed(1)} ${Y(E).toFixed(1)}L${between.map((s) => `${X(s).toFixed(1)} ${Math.max(Y(E), Y(h.v(s))).toFixed(1)}`).join("L")}L${X(right!.at).toFixed(1)} ${Y(E).toFixed(1)}Z`} />}
          <path className="axis" d={`M${L} ${FLOOR + 32}H${X(6)}`} />
          <path className="law" d={`M${ground}`} />
          <path className="beside" d={`M${L - 24} ${Y(E).toFixed(1)}H${X(6) + 24}`} />
          {left && [left, right!].map((e, i) => e.kind !== "out" && <circle key={i} cx={X(e.at).toFixed(1)} cy={Y(E).toFixed(1)} r={6} className={e.kind === "turn" ? "weight" : "found"} />)}
          {y.map((v, i) => (
            <Grip key={i} svg={svg} x={X(i)} y={Y(v)} now={v} min={0} max={3.75} kind="a" label={`The height of the hill at ${i}`} move={(_, b) => lift(i, (FLOOR - b) / T)} nudge={(d) => lift(i, v + d / 4)} />
          ))}
          <Grip svg={svg} x={X(6) + 24} y={Number(Y(E).toFixed(1))} now={Number(E.toFixed(2))} min={0.1} max={HIGH} kind="b" label="The energy" move={(_, b) => setLine((FLOOR - b) / T)} nudge={(d) => setLine(E + d / 20)} />
          <Grip svg={svg} x={X(x)} y={FLOOR + 32} now={x} min={0.1} max={5.9} kind="b" label="The place of the body" move={(a) => set({ x: clamp(Math.round(((a - L) / U) * 10) / 10, 0.1, 5.9) })} nudge={(d) => set({ x: clamp(Math.round((x + d / 10) * 10) / 10, 0.1, 5.9) })} />
        </svg>
        <div>
          {tops.length > 0 ? (
            <Choose names={tops.map((s) => `exactly the summit at ${dec(s, 1)}`)} at={exact ?? -1} on={(i) => set({ exact: i })} label="Put the line exactly on a summit" />
          ) : (
            <p className="lab">This hill has no summit inside the picture.</p>
          )}
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            <p className="big">{big}</p>
            <p>{more}</p>
            {can && <p>Here, at {dec(x, 1)}, its speed is {dec(Math.sqrt(2 * (E - here)))}.</p>}
          </div>
        </div>
      </div>
    </>
  );
}
