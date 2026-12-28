"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { follower } from "./memory";
import "./rates.css";

const YEAR = 365;
/** Days after the hottest day outside, which is taken as the fifteenth of July. */
const GIVEN = [
  { name: "an attic, 2 days late", lag: 2 },
  { name: "a thick wall, 30 days", lag: 30 },
  { name: "29 September", lag: 76 },
  { name: "as late as it can be", lag: 91 },
];
const MONTHS = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"];
const date = (lag: number) => {
  const d = new Date(Date.UTC(2026, 6, 15 + lag));
  return `${d.getUTCDate()} ${MONTHS[d.getUTCMonth()]}`;
};
const [L, W, MID, TALL] = [22, 416, 160, 118];
const X = (day: number) => L + (day / YEAR) * W;
const Y = (v: number) => MID - v * TALL;
const wave = (f: (day: number) => number) => Array.from({ length: 147 }, (_, i) => (i * YEAR) / 146).map((d) => `${X(d).toFixed(1)} ${Y(f(d)).toFixed(1)}`).join("L");
const long = (days: number) => (days < 10 ? `${dec(days, 1)} days` : days < 730 ? `${Math.round(days)} days` : `${dec(days / YEAR, 1)} years`);

/** The reader says when a cellar is warmest, and the law answers how much it forgets and how far it follows. */
export default function OwnCellar() {
  const [lag, put] = useState(76);
  const svg = useRef<SVGSVGElement>(null);
  const set = (v: number) => put(clamp(Math.round(v), 1, 91));
  const { angle, height, half } = follower(lag, YEAR);
  const inner = (d: number) => height * Math.cos((2 * Math.PI * d) / YEAR - angle);
  const [low, high] = [11 - 10 * height, 11 + 10 * height];
  return (
    <>
      <p>The dashed wave is the year outside, from the hottest day to the next one. Pull the warmest day of the cellar to the date you like.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.lag === lag)} on={(i) => put(GIVEN[i].lag)} label="A date to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 330" className="art art--square" role="group" aria-label={`The temperature outside over a year, and that of a cellar which is warmest ${lag} days later`}>
          <path className="axis" d={`M${L} ${MID}H${L + W + 8}`} />
          <path className="guide" d={`M${X(YEAR / 4).toFixed(1)} 26V292`} />
          <text x={X(YEAR / 4)} y={314}>
            a quarter
          </text>
          <text x={L} y={314} style={{ textAnchor: "start" }}>
            15 July
          </text>
          <path className="beside beside--broken" d={`M${wave((d) => Math.cos((2 * Math.PI * d) / YEAR))}`} />
          <path className="law" d={`M${wave(inner)}`} />
          <path className="guide" d={`M${X(lag).toFixed(1)} ${Y(height).toFixed(1)}V${MID}`} />
          <Grip svg={svg} x={Number(X(lag).toFixed(1))} y={Number(Y(height).toFixed(1))} now={lag} min={1} max={91} says={`${date(lag)}, ${lag} days after the hottest day`} kind="a" label="The warmest day of the cellar" move={(x) => set(((x - L) / W) * YEAR)} nudge={(d) => set(lag + d)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "18em" } as React.CSSProperties}>
          <p className="big">
            Warmest on {date(lag)}, {lag} {lag === 1 ? "day" : "days"} late.
          </p>
          <p>Then the cellar halves a gap in about {long(half)}.</p>
          <p>
            Of the wave of the year {height > 0.995 ? "nearly everything" : `${height < 0.1 ? dec(height * 100, 1) : Math.round(height * 100)} percent`} gets in. If the months outside go from 1 to 21 degrees, those inside go from about {dec(low, 1)} to {dec(high, 1)}.
          </p>
          <p>{lag === 91 ? "One day more, and it would be beyond a quarter of a year. This law cannot do that, however slow the cellar is." : lag > 80 ? "The nearer to a quarter of a year, the less is left of the wave." : lag < 8 ? "So quick a room follows the year almost at once. Its lag is nearly 1/a." : "The date alone has fixed all this."}</p>
        </div>
      </div>
      <p className="lab" style={{ marginTop: 12 }}>Calculated for surroundings that are one wave, and long after the beginning.</p>
    </>
  );
}
