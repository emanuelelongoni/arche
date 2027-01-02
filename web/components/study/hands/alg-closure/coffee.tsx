"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp } from "../numbers";
import { most } from "./fits";
import "../alg-shared/small.css";

const x = (euro: number) => 26 + euro * 24;
const GIVEN = [
  { name: "the café of the beginning", each: 3, extra: 0 },
  { name: "one euro for each order", each: 3, extra: 1 },
  { name: "cheap, but not for one", each: 1, extra: 6 },
];

/** Prices that the reader sets, and money that is pulled along a line: the best answer, or none. */
export default function Coffee() {
  const [each, setEach] = useState(4);
  const [extra, setExtra] = useState(2);
  const [y, setY] = useState(13);
  const svg = useRef<SVGSVGElement>(null);
  const n = most(each, extra, y);
  const costs = [...Array(21).keys()].map((k) => ({ k, at: extra + k * each })).filter((c) => c.at <= 20);
  const best = n === null ? null : extra + n * each;
  return (
    <>
      <p>
        A coffee costs <Scrub value={each} min={1} max={8} label="Euros for a coffee" on={setEach} /> and each order <Scrub value={extra} min={0} max={8} label="Euros for an order" on={setExtra} /> euros extra. Pull your money along the line.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.each === each && g.extra === extra)} on={(i) => (setEach(GIVEN[i].each), setExtra(GIVEN[i].extra))} label="Prices to begin with" />
      <svg ref={svg} viewBox="0 0 532 118" className="art art--square" role="group" aria-label="Euros from 0 to 20, and how many coffees one gets">
        <path className="axis" d={`M${x(0)} 60H${x(20)}`} />
        {best !== null && best !== y && <path className="gap" d={`M${x(best)} 60H${x(y)}`} />}
        {[...Array(21).keys()].map((e) => (
          <g key={e}>
            <path className="axis" d={`M${x(e)} 56V64`} />
            {e % 5 === 0 && (
              <text x={x(e)} y={102}>
                {e}
              </text>
            )}
          </g>
        ))}
        {costs.map((c) => (
          <g key={c.k}>
            <circle cx={x(c.at)} cy={60} r={c.k === n ? 8 : 5} className="dot-a" />
            <text x={x(c.at)} y={34} style={c.k === n ? { fontWeight: 600, fill: "var(--ink)", fontSize: 21 } : undefined}>
              {c.k}
            </text>
          </g>
        ))}
        <Grip svg={svg} x={x(y)} y={60} now={y} min={0} max={20} says={`${y} euros`} kind="b" label="Your money" move={(px) => setY(clamp(Math.round((px - 26) / 24), 0, 20))} nudge={(d) => setY(clamp(y + d, 0, 20))} />
      </svg>
      <div aria-live="polite" style={{ minHeight: "5.4em" }}>
        <p className="big">{n === null ? "No answer." : `For ${y} ${y === 1 ? "euro" : "euros"} the best answer is ${n}.`}</p>
        <p>
          {n === null
            ? `You have ${y}, and even an order of nothing costs ${extra}. The set of all that you can order is empty, so it has no greatest element.`
            : `${n === 0 ? "An order of nothing" : `${n} ${n === 1 ? "coffee" : "coffees"}`} cost${n > 1 ? "" : "s"} ${best}. ${best === y ? "Nothing is left over." : `${y - best!} ${y - best! === 1 ? "is" : "are"} left over, and this is not enough for one more.`}`}
        </p>
        <p>{extra ? `Below ${extra} there is no answer at all.` : "Here there is an answer for every amount, also for 0."}</p>
      </div>
    </>
  );
}
