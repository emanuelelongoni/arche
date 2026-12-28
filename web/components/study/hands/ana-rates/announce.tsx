"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp } from "../numbers";
import { FIRST, LAST, announced, people } from "./people";
import "./rates.css";

const GIVEN = [
  { name: "all numbers up to 1960", from: 1700, to: 1960 },
  { name: "up to 1900", from: 1700, to: 1900 },
  { name: "sixty years, up to 2020", from: 1960, to: 2020 },
  { name: "everything", from: 1700, to: 2020 },
];
const END = 2130;
const [L, R, FLOOR] = [24, 440, 300];
const X = (year: number) => L + ((year - FIRST) / (END - FIRST)) * (R - L);
const Y = (v: number) => FLOOR - v * 160;
const YEARS = Array.from({ length: (LAST - FIRST) / 10 + 1 }, (_, i) => FIRST + 10 * i);

/** Somebody who knows the numbers of some years lays a straight line through one over them, and announces a last day. */
export default function Announce() {
  const [{ from, to }, set] = useState({ from: GIVEN[0].from, to: GIVEN[0].to });
  const svg = useRef<SVGSVGElement>(null);
  const setFrom = (y: number) => set({ from: clamp(Math.round(y / 10) * 10, FIRST, to - 10), to });
  const setTo = (y: number) => set({ from, to: clamp(Math.round(y / 10) * 10, from + 10, LAST) });
  const back = (x: number) => FIRST + ((x - L) / (R - L)) * (END - FIRST);
  const { lastDay, line } = announced(from, to)!;
  const day = Math.round(lastDay);
  const shown = Math.min(lastDay, END);
  return (
    <>
      <p>
        Somebody knows the number of people from <Scrub value={from} min={FIRST} max={to - 10} step={10} label="The first year they know" show={String} on={setFrom} /> to{" "}
        <Scrub value={to} min={from + 10} max={LAST} step={10} label="The last year they know" show={String} on={setTo} />, every ten years, and lays the best straight line through one divided by it.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.from === from && g.to === to)} on={(i) => set({ from: GIVEN[i].from, to: GIVEN[i].to })} label="What somebody knows" />
      <div className="duo">
      <svg ref={svg} viewBox="0 0 460 345" className="art art--square" role="group" aria-label={`One divided by the number of people from 1700 to 2020, and the line through the years from ${from} to ${to}`}>
        <path className="axis" d={`M${L - 14} ${FLOOR}H${R + 14}`} />
        {[1700, 1800, 1900, 2000, 2100].map((y) => (
          <g key={y}>
            <path className="axis" d={`M${X(y)} ${FLOOR}v7`} />
            <text x={X(y)} y={FLOOR + 36}>
              {y}
            </text>
          </g>
        ))}
        <path className="beside" d={`M${X(from).toFixed(1)} ${Y(line(from)).toFixed(1)}L${X(shown).toFixed(1)} ${Y(line(shown)).toFixed(1)}`} />
        {YEARS.map((y) => (
          <circle key={y} cx={X(y)} cy={Y(1 / people(y))} r={4} className={y >= from && y <= to ? "dot-a" : "unknown"} />
        ))}
        {lastDay <= END && <circle cx={X(lastDay)} cy={FLOOR} r={8} className="found" />}
        <Grip svg={svg} x={X(from)} y={FLOOR} now={from} min={FIRST} max={to - 10} kind="a" label="The first year they know, on the line of years" move={(x) => setFrom(back(x))} nudge={(d) => setFrom(from + 10 * d)} />
        <Grip svg={svg} x={X(to)} y={FLOOR} now={to} min={from + 10} max={LAST} kind="a" label="The last year they know, on the line of years" move={(x) => setTo(back(x))} nudge={(d) => setTo(to + 10 * d)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
        <p className="big">
          They announce the year <b>{day}</b>.
        </p>
        <p>
          {day <= to ? `By then the line should have reached the bottom, and they already know that it has not.` : `That is ${day - to} ${day - to === 1 ? "year" : "years"} after the last number they know.`}{" "}
          {day <= to
            ? "So they see at once that the law does not fit their numbers."
            : day <= LAST
              ? `The hollow points tell what came. In ${LAST} there were ${people(LAST).toFixed(1)} billion people.`
              : to < LAST
                ? "The hollow points tell what came: look whether they stay on the line."
                : "This ten-year series ends here. Look how its last points lie beside the line."}
        </p>
      </div>
      </div>
      <p className="lab" style={{ marginTop: 12 }}>A plain straight line through estimated numbers. It is not the calculation of the three researchers.</p>
    </>
  );
}
