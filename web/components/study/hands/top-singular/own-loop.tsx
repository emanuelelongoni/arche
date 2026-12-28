"use client";

import { useRef, useState } from "react";
import { Choose, Grip, signed } from "../kit";
import { clamp } from "../numbers";
import { curve, distance, turns, type Point } from "./turns";
import "./own-loop.css";

const HOLES: Point[] = [[150, 200], [320, 200]];
const GIVEN: { name: string; line: Point[] }[] = [
  { name: "around one point", line: [[60, 200], [100, 290], [190, 300], [235, 210], [205, 115], [110, 105]] },
  { name: "a figure of eight", line: [[70, 130], [70, 270], [235, 215], [400, 130], [400, 270], [235, 185]] },
  { name: "between the points", line: [[235, 60], [205, 130], [215, 260], [235, 340], [262, 260], [270, 130]] },
];
const HOLD = 9;
const count = (n: number) => (!n ? "not at all" : `${Math.abs(n) === 1 ? "once" : Math.abs(n) === 2 ? "twice" : `${Math.abs(n)} times`} ${n > 0 ? "against the clock" : "with the clock"}`);

/** A closed line in the plane without two points, which the reader pulls: how often it goes around each, and when that changes. */
export default function OwnLoop() {
  const svg = useRef<SVGSVGElement>(null);
  const [line, set] = useState(GIVEN[0].line);
  const [first, begin] = useState([1, 0]);
  const drawn = curve(line);
  const over = HOLES.findIndex((h) => distance(drawn, h) < HOLD);
  const now = HOLES.map((h) => turns(drawn, h));
  const same = now.every((n, i) => n === first[i]);
  const put = (i: number, x: number, y: number) => set(line.map((p, j) => (j === i ? [clamp(Math.round(x), 20, 450), clamp(Math.round(y), 20, 380)] : p)));
  return (
    <>
      <p>The plane without two points. Pull the closed line by its six dots, wherever you like. Or begin with a line</p>
      <Choose
        names={GIVEN.map((g) => g.name)}
        at={GIVEN.findIndex((g) => g.line.join() === line.join())}
        on={(i) => {
          set(GIVEN[i].line);
          begin(HOLES.map((h) => turns(curve(GIVEN[i].line), h)));
        }}
        label="A line to begin with"
      />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 470 400" className="art art--square ownloop" role="group" aria-label={`A closed line. It goes around the left point ${count(now[0])}, and around the right one ${count(now[1])}.`}>
          <path className="string" d={`M${drawn.map((p) => p.join(" ")).join("L")}Z`} />
          {drawn
            .filter((_, i) => i % 24 === 12)
            .map(([x, y], i) => {
              const [z, w] = drawn[(i * 24 + 13) % drawn.length];
              return <path key={i} className="ahead" transform={`translate(${x} ${y}) rotate(${((Math.atan2(w - y, z - x) * 180) / Math.PI).toFixed(1)})`} d="M8 0L-6 6.5L-6 -6.5Z" />;
            })}
          {HOLES.map(([x, y], i) => (
            <g key={i}>
              <circle className="hole" cx={x} cy={y} r={HOLD} data-hit={over === i || undefined} />
              <text className="sym" x={x} y={y - 18}>
                {"pq"[i]}
              </text>
            </g>
          ))}
          {line.map(([x, y], i) => (
            <Grip key={i} svg={svg} x={x} y={y} now={i + 1} says={`${x} to the right, ${400 - y} up`} kind="a" label={`Dot ${i + 1} of the line`} move={(a, b) => put(i, a, b)} nudge={(d, upright) => (upright ? put(i, x, y - 8 * d) : put(i, x + 8 * d, y))} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {over >= 0 ? (
            <>
              <p className="big">Stop. The line runs into {"pq"[over]}.</p>
              <p>This point does not belong to the space. So the line, as it lies now, is no line in it, and a film may not contain this picture.</p>
            </>
          ) : (
            <>
              <p className="big">
                Around p: {signed(now[0])}. Around q: {signed(now[1])}.
              </p>
              <p>
                It goes around p {count(now[0])}, and around q {count(now[1])}. {now.every((n) => !n) ? "Homology asks for nothing else than these two numbers, and so the line is a border." : "So it is no border in this space."}
              </p>
              <p>
                {same
                  ? "The line with which you began has the same two numbers, and so it is in the same class. As long as you do not pull the line across p or q, this will not change."
                  : `At the beginning the numbers were ${signed(first[0])} and ${signed(first[1])}. So you have pulled the line across a point. This is another class, and no film in this space leads from the one line to the other.`}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
