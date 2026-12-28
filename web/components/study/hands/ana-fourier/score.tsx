"use client";

import "./score.css";
import { useRef } from "react";
import { Choose, Grip, kept, Mixed } from "../kit";
import { clamp } from "../numbers";
import { length, pieces, serving, TIMES, tops } from "./tiles";

const LINES: [string, number[]][] = [
  ["At rest", [5, 5, 5, 5, 5, 5, 5, 5]],
  ["Climbing", [0, 1, 2, 3, 4, 5, 6, 7]],
  ["Restless", [1, 5, 3, 7, 2, 6, 3, 5]],
  ["At the bottom", [0, 0, 0, 0, 0, 0, 0, 0]],
];
const own = kept({ line: LINES[0][1] });
const [CW, RH, LEFT, FOOT] = [74, 44, 40, 372];
const X = (c: number) => LEFT + CW * c;
const Y = (f: number) => FOOT - RH * f;

/** The reader draws the height of the cut at each of eight times, and sees which tiles serve it. */
export default function Score() {
  const { line } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const put = (c: number, n: number) => own.set({ line: line.map((v, i) => (i === c ? clamp(Math.round(n), 0, 7) : v)) });
  const used = serving(line);
  const top = tops(used);
  const long = length(top);
  const still = line.every((v) => v === line[0]);
  return (
    <>
      <p>Pull the line up and down, at each time as you like. Below it lies what the cut keeps.</p>
      <Choose names={LINES.map(([n]) => n)} at={LINES.findIndex(([, l]) => l.every((v, i) => v === line[i]))} on={(i) => own.set({ line: LINES[i][1] })} label="A line to begin with" />
      <svg ref={svg} viewBox="0 0 660 410" className="art" role="group" aria-label="The cut, and the tiles that serve it">
        {used.map((t) => (
          <rect key={`${t.k} ${t.from} ${t.low}`} className="score-piece" x={X(t.from) + 2} y={Y(t.low + (t.high - t.low) / 2) + 2} width={CW * t.wide - 4} height={(RH * (t.high - t.low)) / 2 - 4} rx={5} />
        ))}
        {used.flatMap((t) => t.at.map((c) => <rect key={`${t.k} ${c}`} className="score-mine" x={X(c) + 7} y={Y(t.low + (t.high - t.low) / 2) + 7} width={CW - 14} height={(RH * (t.high - t.low)) / 2 - 14} rx={4} />))}
        {top.map((t) => (
          <rect key={`${t.k} ${t.from} ${t.low}`} className="score-top" x={X(t.from) + 2} y={Y(t.high) + 2} width={CW * t.wide - 4} height={RH * (t.high - t.low) - 4} rx={6} />
        ))}
        <path className="axis" d={`M${X(0)} ${Y(8)}V${Y(0)}H${X(8)}`} />
        <path className="score-line" d={"M" + line.map((v, c) => `${X(c)} ${Y(v)}H${X(c + 1)}`).join("L")} />
        {line.map((v, c) => (
          <Grip key={c} svg={svg} x={X(c + 0.5)} y={Y(v)} now={v} min={0} max={7} kind="a" label={`The height of the cut at time ${c + 1}`} move={(_, y) => put(c, (FOOT - y) / RH)} nudge={(d) => put(c, v + d)} />
        ))}
        <text x={X(8)} y={FOOT + 30} style={{ textAnchor: "end" }}>
          time
        </text>
        <text x={X(0)} y={Y(8) - 6} data-start="">
          frequency
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        {used.length === 0 ? (
          <>
            <p className="big">Nothing is kept, and no tile is needed.</p>
            <p>The line lies at the bottom at every time.</p>
          </>
        ) : (
          <>
            <p className="big">
              {used.length} {used.length === 1 ? "tile serves" : "tiles serve"} your line. {used.length === 1 ? "It is a top" : top.length === 1 ? "One of them is a top" : `${top.length} of them are tops`}, and the {top.length === 1 ? "top has the length" : "tops have the total length"} <Mixed v={long} />.
            </p>
            <p>
              {still
                ? `The line rests at ${line[0]} = ${pieces(line[0]).join(" + ")}. Every tile that serves it contains the same frequency, so tops of the same length lie side by side and fill the round once.`
                : long > 1
                  ? "The line moves so much that tops with different frequencies share the same time. In total they are longer than the tops of any line at rest."
                  : "The line moves, and still the tops need no more time than one round."}
            </p>
          </>
        )}
      </div>
      <p className="lab">Pale: the lower half of each tile that serves the line. Dark: the times at which it does so. Framed: the tops.</p>
    </>
  );
}
