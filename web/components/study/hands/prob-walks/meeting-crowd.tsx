"use client";

import "./crowd.css";
import { useMemo, useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { Say, round } from "../prob-shared/parts";
import { means, run, weight } from "./crowd";

const [LEFT, RIGHT, TOP, FLOOR] = [56, 586, 16, 284];
const HIGHEST = 40;

/** Two walkers in one tooth: how often they meet before the avenue, and what the meetings weigh. */
export default function MeetingCrowd() {
  const [h, put] = useState(10);
  const [seed, other] = useState(1);
  const now = useMemo(() => run(h, seed), [h, seed]);
  const mean = means(h);
  const top = Math.max(2 * h, ...now.a, ...now.b);
  const X = (m: number) => round(LEFT + ((RIGHT - LEFT) * m) / (h * h));
  const Y = (k: number) => round(FLOOR - ((FLOOR - TOP) * k) / top);
  const path = (w: number[]) => w.map((k, m) => `${m ? "L" : "M"}${X(m)} ${Y(k)}`).join("");
  const n = now.met.length;
  const stopped = !now.a.at(-1) || !now.b.at(-1);
  return (
    <>
      <p>
        Two walkers stand together at the height <Scrub value={h} min={1} max={HIGHEST} px={9} label="Height of the first meeting" show={String} on={put} />. They are followed for {h * h} {h === 1 ? "step" : "steps"}, or until one of them comes to the avenue. Pull the height.
      </p>
      <div className="duo">
        <svg viewBox="0 0 600 330" className="art" role="img" aria-label={`The heights of the two walkers, step by step. They are together ${n} ${n === 1 ? "time" : "times"}.`}>
          <path className="axis" d={`M${LEFT} ${FLOOR}H${RIGHT}`} />
          <path className="guide" d={`M${LEFT} ${Y(h)}H${RIGHT}`} />
          <text x={LEFT - 28} y={Y(h) + 7}>
            {h}
          </text>
          <text x={(LEFT + RIGHT) / 2} y={318}>
            avenue
          </text>
          <path className="crowd-line" d={path(now.a)} />
          <path className="crowd-line crowd-line--other" d={path(now.b)} />
          {now.met.map((m) => (
            <circle key={m} className="crowd-met" cx={X(m)} cy={Y(now.a[m])} r={4.5} />
          ))}
        </svg>
        <Say tall={12.5} narrow={17}>
          <p className="big">
            {n === 1 ? "Here they are together only at the start." : `Here they are together ${n} times.`} Weight: {dec(weight(now), 2)}.
          </p>
          <p>
            On average it is {dec(mean.meetings, 1)} times, with the weight {dec(mean.weight, 2)}.{" "}
            {h < 5 ? "Pull the height up, and watch which of the two averages moves." : "The number of meetings grows with the height. Their weight stays where it is."}
          </p>
          <p>{stopped ? "One of them has come to the avenue." : "Neither has seen the avenue yet."}</p>
        </Say>
      </div>
      <div className="hands__acts">
        <button type="button" className="btn" onClick={() => other(seed + 1)}>
          Other steps
        </button>
      </div>
    </>
  );
}
