"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { limit, open, type Verdict } from "./decide";
import "./filters.css";

const X = (n: number) => 24 + n * 46;
const Y = (v: number) => 180 - v * 40;
const TWO = [null, 1, 0];
const THREE = [null, 1, 2, 0];

/** The reader decides which sets of places are large, and the page says which limits this fixes for a sequence of the reader's that repeats after six places. */
export default function OwnVerdict() {
  const svg = useRef<SVGSVGElement>(null);
  const [v, decide] = useState<Verdict>({ two: null, three: null });
  const [six, put] = useState([1, 3, 1, 3, 1, 2]);
  const left = open(v);
  const [here, moved] = [limit(v, six), limit(v, six, 1)];
  const set = (i: number, h: number) => put(six.map((w, j) => (j === i ? clamp(Math.round(h * 2) / 2, 0, 4) : w)));
  return (
    <>
      <p>Your sequence repeats after six places. Pull its values. Now decide which sets of places are large. Of the odd and the even places,</p>
      <Choose names={["not decided", "the odd ones", "the even ones"]} at={TWO.indexOf(v.two)} on={(i) => decide({ ...v, two: TWO[i] })} label="By 2" />
      <p>and of the places that leave the same remainder on division by 3,</p>
      <Choose names={["not decided", "1, 4, 7, …", "2, 5, 8, …", "3, 6, 9, …"]} at={THREE.indexOf(v.three)} on={(i) => decide({ ...v, three: THREE[i] })} label="By 3" />
      <svg ref={svg} viewBox="0 0 640 236" className="art art--square" role="group" aria-label="Your sequence at the places 1 to 12">
        <path className="axis" d="M0 180H640" />
        {Array.from({ length: 12 }, (_, i) => i + 1).map((n) => {
          const i = (n - 1) % 6;
          const on = left.includes(i + 1);
          return (
            <g key={n} opacity={on ? 1 : 0.3}>
              <path className="stem" d={`M${X(n)} 180V${Y(six[i])}`} />
              {n > 6 && <circle className="term" cx={X(n)} cy={Y(six[i])} r={7} />}
              <text x={X(n)} y={216}>
                {n}
              </text>
            </g>
          );
        })}
        {six.map((h, i) => (
          <Grip key={i} svg={svg} x={X(i + 1)} y={Y(h)} now={h} min={0} max={4} kind={left.includes(i + 1) ? "a" : "b"} label={`The value at the place ${i + 1}`} move={(_, y) => set(i, (180 - y) / 40)} nudge={(d) => set(i, h + d / 2)} />
        ))}
        <text x={614} y={150} className="cap">
          …
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">{here === null ? "The limit is not decided yet." : `The limit is ${dec(here, 1)}.`}</p>
        <p>
          {left.length === 6
            ? here === null
              ? "It will be one of the values of the sequence, and never a value in between."
              : "All values are equal, so nothing depends on your decisions."
            : left.length === 1
              ? `The places ${left[0]}, ${left[0] + 6}, ${left[0] + 12}, … are large, as an intersection of two large sets. All of them carry this one value.`
              : `The places that are still in question lie in the large set you have named. ${here === null ? "There the sequence has more than one value." : "There the sequence has only one value, so the other question does not matter."}`}
        </p>
        <p>{moved === null ? "For the same sequence moved by one place it is still open." : here === null ? `The same sequence, moved by one place, has the limit ${dec(moved, 1)}.` : moved === here ? "Moved by one place, the sequence has the same limit." : `Moved by one place, the sequence has the limit ${dec(moved, 1)}. This limit does not ignore a move.`}</p>
      </div>
    </>
  );
}
