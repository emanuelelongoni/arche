"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { Say, about, graph, plain, round } from "../prob-shared/parts";
import { spread } from "./points";

const GIVEN = [
  { name: "almost evenly", at: [-1, -0.3, 0.3, 1] },
  { name: "half at each end", at: [-1, -1, 1, 1] },
  { name: "close together", at: [0.1, 0.2, 0.3, 0.4] },
  { name: "all at one place", at: [0.4, 0.4, 0.4, 0.4] },
];
const [X, Y] = [(x: number) => 300 + x * 180, (sd: number) => 140 - sd * 62];

/** Four places for a line between −1 and 1, and how sure the line then is above each place. */
export default function OwnPlaces() {
  const svg = useRef<SVGSVGElement>(null);
  const [at, put] = useState([-0.2, 0, 0.1, 0.6]);
  const { mean, S, above } = spread(at);
  const move = (i: number, x: number) => put(at.map((v, j) => (j === i ? clamp(Math.round(x * 10) / 10, -1, 1) : v)));
  const sd = (x: number) => Math.sqrt(above(x));
  const seen = Math.max(...at) - Math.min(...at);
  const middle = at.some((x) => Math.abs(x) < 1);
  return (
    <>
      <p>Four heights are to be measured, at places between −1 and 1. Pull the places.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.at.join() === at.join())} on={(i) => put(GIVEN[i].at)} label="Places to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 330" className="art" role="group" aria-label={S ? "The line with its standard deviation on both sides" : "All places are equal"}>
          {S > 0 && (
            <>
              {/* The band is cut at the edge of its window, and goes on beyond it. */}
              <svg x={12} y={Y(1.75)} width={576} height={Y(-1.75) - Y(1.75)} viewBox={`12 ${Y(1.75)} 576 ${Y(-1.75) - Y(1.75)}`}>
                <path className="pb-band" d={`${graph(sd, -1.6, 1.6, X, Y)}${graph((x) => -sd(-x), -1.6, 1.6, (x) => X(-x), Y).replace("M", "L")}Z`} />
              </svg>
              <path className="pb-line" d={`M${X(-1.6)} ${Y(0)}H${X(1.6)}`} />
              <path className="guide" d={`M${round(X(mean))} ${Y(sd(mean))}V${Y(-sd(mean))}`} />
            </>
          )}
          {!S && <path className="pb-line" d={`M${round(X(mean))} ${Y(0.5)}V${Y(-0.5)}`} />}
          <path className="axis" d={`M${X(-1)} 270H${X(1)}M${X(-1)} 262v16M${X(1)} 262v16`} />
          <text x={X(-1)} y={316}>
            −1
          </text>
          <text x={X(1)} y={316}>
            1
          </text>
          {at.map((x, i) => (
            <Grip key={i} svg={svg} x={round(X(x))} y={270 - 15 * at.slice(0, i).filter((v) => v === x).length} now={x} min={-1} max={1} says={dec(x, 1)} kind="a" label={`Place ${i + 1}`} move={(px) => move(i, (px - 300) / 180)} nudge={(d) => move(i, x + d / 10)} />
          ))}
        </svg>
        <Say tall={12.2} narrow={16.9}>
          {S ? (
            <>
              <p className="big">
                The slope has the variance {about(1 / S)} <i>σ</i>².
              </p>
              <p>
                <i>S</i> = {plain(S)}. The line is surest above {plain(mean)}, where the variance of its height is ¼ <i>σ</i>².{" "}
                {middle ? (S > 3 ? "No four places between −1 and 1 give less than 0.25." : seen <= 0.5 ? "The places lie close together, so S is small. The farther from the centre, the less sure is the line." : "A larger S makes the slope surer.") : at.filter((x) => x > 0).length === 2 ? "This is the least that four places allow. But nothing was measured in between, and you would not see it if the heights bent." : "Two at each end would give S = 4."}
              </p>
            </>
          ) : (
            <>
              <p className="big">No slope at all.</p>
              <p>
                <i>S</i> = 0. The height above {plain(mean)} is known with the variance ¼ <i>σ</i>², and every slope fits equally well.
              </p>
            </>
          )}
        </Say>
      </div>
    </>
  );
}
