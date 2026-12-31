"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { dust, MID, P, Q, spoils, type Hole } from "./routes";
import "./fan.css";

const FEW: Hole[] = [
  { x: 190, y: 120 },
  { x: 255, y: 232 },
  { x: 410, y: 160 },
  { x: 470, y: 92 },
];
const SETS = [
  { name: "one hole", holes: [{ x: 250, y: 160 }] },
  { name: "four holes", holes: FEW },
  { name: "a dust of 90", holes: dust(90) },
];
const [LO, HI] = [16, 304];
/** Places on the middle line are compared after rounding, everywhere in the same way. */
const round = (y: number) => Math.round(y * 1e6) / 1e6;

/** Two points, holes, and one route for each point of the line in the middle. */
export default function Fan() {
  const [at, choose] = useState(1);
  const [holes, put] = useState(SETS[1].holes);
  const [m, go] = useState(160);
  const svg = useRef<SVGSVGElement>(null);
  const bad = holes.map((h) => {
    const y = spoils(h);
    return y === null ? null : round(y);
  });
  const seen = bad.filter((h): h is number => h !== null && h >= LO && h <= HI);
  // Close to a spoilt place one means that place.
  const to = (y: number) => {
    const v = round(clamp(y, LO, HI));
    const near = seen.reduce((a, b) => (Math.abs(b - v) < Math.abs(a - v) ? b : a), Infinity);
    go(Math.abs(near - v) < 1.5 ? near : v);
  };
  const met = holes.filter((_, i) => bad[i] === m);
  // Two pins may stand at one point, and two holes may share a mark. Count each point and each mark once.
  const points = (hs: Hole[]) => new Set(hs.map((h) => `${h.x} ${h.y}`)).size;
  const [marks, all, stopping] = [new Set(seen).size, points(holes), points(met)];
  // A hole at p or q itself would stop every route.
  const move = (i: number, x: number, y: number) => [P, Q].every((e) => Math.hypot(x - e.x, y - e.y) > 16) && put(holes.map((h, j) => (j === i ? { x: clamp(x, 20, 620), y: clamp(y, 20, 300) } : h)));
  const free = () => {
    // The middle of the widest stretch between spoilt places.
    const s = [LO, ...seen.sort((a, b) => a - b), HI];
    const k = s.slice(1).reduce((best, v, i) => (v - s[i] > s[best + 1] - s[best] ? i : best), 0);
    go(round((s[k] + s[k + 1]) / 2));
  };
  const some = holes.length <= 4;
  return (
    <>
      <p>Pull the point m along the middle line.{some && " You can move the holes too."}</p>
      <Choose names={SETS.map((s) => s.name)} at={at} on={(i) => (choose(i), put(SETS[i].holes))} label="Holes" />
      <svg ref={svg} viewBox="0 0 640 320" className="art fan" role="group" aria-label="Routes from p to q">
        <path className="guide" d={`M${MID} ${LO}V${HI}`} />
        <path className={met.length ? "route route--stopped" : "route"} d={`M${P.x} ${P.y}L${MID} ${m}L${Q.x} ${Q.y}`} />
        {seen.map((h, i) => (
          <path key={i} className="spoilt" d={`M${MID - 8} ${h}H${MID + 8}`} />
        ))}
        {!some && holes.map((h, i) => <circle key={i} className={met.includes(h) ? "pin pin--met" : "pin"} cx={h.x} cy={h.y} r={3.4} />)}
        {some && holes.map((h, i) => <Grip key={i} svg={svg} x={h.x} y={h.y} now={Math.round(h.x)} min={20} max={620} says={`${Math.round(h.x)} across, ${Math.round(h.y)} down`} kind="b" label={`Hole ${i + 1}`} move={(x, y) => move(i, x, y)} nudge={(d, up) => move(i, h.x + (up ? 0 : 4 * d), h.y - (up ? 4 * d : 0))} />)}
        <circle className="dot-a" cx={P.x} cy={P.y} r={6} />
        <circle className="dot-a" cx={Q.x} cy={Q.y} r={6} />
        <text className="cap" x={P.x - 20} y={P.y + 6}>
          p
        </text>
        <text className="cap" x={Q.x + 20} y={Q.y + 6}>
          q
        </text>
        <Grip svg={svg} x={MID} y={m} now={Math.round(160 - m)} min={160 - HI} max={160 - LO} kind="a" label="The point m" move={(_, y) => to(y)} nudge={(d) => to(m - 4 * d)} />
        <text className="cap" x={MID + 24} y={m - 10}>
          m
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{met.length ? `This route is stopped${stopping > 1 ? `, by ${stopping} holes at once` : ""}.` : "This route is free."}</p>
        <p>
          Each hole marks at most one place on the middle line. {holes.length === 1 ? (seen.length ? "Your hole spoils one route that you can see here." : "If your hole spoils a route, its point m lies beyond the part of the line that you can reach here.") : `You see ${marks} ${marks === 1 ? "mark" : "marks"} here for ${all} ${all === 1 ? "hole" : "holes"}${marks < all ? ". Some holes share a mark, or have it beyond the part of the line that you can reach, or lie beside all routes" : ""}.`}
        </p>
        {met.length > 0 && (
          <p>
            <button type="button" className="drill__link" onClick={free}>
              Go to a free one
            </button>
          </p>
        )}
      </div>
    </>
  );
}
