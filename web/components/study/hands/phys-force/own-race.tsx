"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { arrives, late, together, way, type Push } from "./falls";
import "./falls.css";

/** The way after which a single case notices the air, in metres. An estimate, as in the text. */
const CASE = 0.2;
const TOP = 6;
const LAWS: { push: Push; name: React.ReactNode }[] = [
  { push: "square", name: <>goes with v²</> },
  { push: "speed", name: <>goes with v</> },
  { push: "none", name: "is 0" },
];
const [FLOOR, U] = [396, 60];
const Y = (h: number) => FLOOR - h * U;
/** At most two decimals, and none that are 0. */
const short = (v: number) => dec(v, 2).replace(/\.?0+$/, "");
const metres = (h: number) => `${short(h)} m`;

/** Several nested cases against a single one, each from its own height. */
export default function OwnRace() {
  const [{ push, n, high, low, at }, put] = useState({ push: "square" as Push, n: 4, high: 2, low: 1, at: 0 });
  const set = (s: Partial<{ push: Push; n: number; high: number; low: number; at: number }>) => put((o) => ({ ...o, at: 0, ...s }));
  const svg = useRef<SVGSVGElement>(null);
  const [many, one] = [arrives(push, CASE, high, n), arrives(push, CASE, low)];
  const last = Math.max(many, one);
  const t = (at / 100) * last;
  const height = (v: number) => clamp(Math.round(v * 10) / 10, 0.2, TOP);
  const cup = (x: number, count: number, h: number, end: number) => {
    const y = Y(t >= end ? 0 : Math.max(0, h - way(push, CASE, t, count)));
    return Array.from({ length: count }, (_, i) => <path key={i} className={count > 1 || x < 200 ? "cup" : "cup cup--one"} d={`M${x - 26} ${(y - 15 - i * 3).toFixed(1)}L${x - 17} ${(y - i * 3).toFixed(1)}H${x + 17}L${x + 26} ${(y - 15 - i * 3).toFixed(1)}`} />);
  };
  const gap = late(push, CASE, n, high, low);
  const left = n === 1 ? "the left one" : `the ${n}`;
  const right = n === 1 ? "the right one" : "the single one";
  const first = gap > 0 ? right : left;
  const close = Math.abs(gap) < 0.005;
  const same = together(push, CASE, n, low);
  const [H, L] = [high * 3, low * 3];
  const again = late(push, CASE, n, H, L);
  const verb = gap < 0 && n > 1 ? "arrive" : "arrives";
  const comes = (g: number) => (Math.abs(g) < 0.005 ? "less than 0.005 seconds would lie between them" : `${left} would come in ${dec(Math.abs(g))} seconds ${g > 0 ? "later" : "earlier"}`);
  return (
    <>
      <p>
        Put <Scrub value={n} min={1} max={9} px={22} label="How many cases on the left" show={String} on={(v) => set({ n: v })} /> {n === 1 ? "case" : "cases into one another"} on the left, and one on the right. Pull both to the height you want. The push of the air
      </p>
      <Choose names={LAWS.map((l) => l.name)} at={LAWS.findIndex((l) => l.push === push)} on={(i) => set({ push: LAWS[i].push })} label="The push of the air" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 420" className="art art--square" role="group" aria-label={`Paper cases that fall from ${metres(high)} and from ${metres(low)}`}>
          <path className="axis" d={`M60 ${FLOOR}H400`} />
          {[1, 2, 3, 4, 5, 6].map((h) => (
            <g key={h}>
              <path className="guide" d={`M60 ${Y(h)}H400`} opacity={0.6} />
              <text x={30} y={Y(h) + 6}>
                {h} m
              </text>
            </g>
          ))}
          {cup(150, n, high, many)}
          {cup(300, 1, low, one)}
          <Grip svg={svg} x={98} y={Y(high)} now={high} min={0.2} max={TOP} says={metres(high)} kind="a" label="The height on the left" move={(_, y) => set({ high: height((FLOOR - y) / U) })} nudge={(d) => set({ high: height(high + d / 10) })} />
          <Grip svg={svg} x={352} y={Y(low)} now={low} min={0.2} max={TOP} says={metres(low)} kind="b" label="The height on the right" move={(_, y) => set({ low: height((FLOOR - y) / U) })} nudge={(d) => set({ low: height(low + d / 10) })} />
        </svg>
        <div>
          <label className="zoom">
            Let them fall
            <input type="range" min={0} max={100} value={at} aria-valuetext={`after ${dec(t)} seconds`} onChange={(e) => put((o) => ({ ...o, at: Number(e.target.value) }))} />
          </label>
          <p className="lab">
            {dec(t)} seconds after the start, from {metres(high)} and {metres(low)}
          </p>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13.5em" } as React.CSSProperties}>
            <p className="big">
              {close ? "They arrive together, or nearly so." : `${first[0].toUpperCase()}${first.slice(1)} ${verb} first, by ${dec(Math.abs(gap))} seconds.`}
            </p>
            <p>
              {n === 1 && high === low
                ? "These are two equal cases from one height, so whatever the air does, it does it to both."
                : `To arrive exactly together with ${right}, ${left} would have to start at ${Math.abs(same * 10 - Math.round(same * 10)) < 1e-9 ? short(same) : `about ${dec(same)}`} metres.`}
            </p>
            {!(n === 1 && high === low) && (
              <p>
                From three times both heights, {short(H)} and {short(L)} metres, {comes(again)}.
              </p>
            )}
          </div>
        </div>
      </div>
      <p className="lab" style={{ marginTop: 12 }}>Calculated{push === "none" ? ", with no air at all." : ". The final speed of a single case is taken as 1.4 metres per second, which is an estimate."}</p>
    </>
  );
}
