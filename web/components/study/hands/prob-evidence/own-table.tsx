"use client";

import { useRef, useState } from "react";
import { Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { Say, round } from "../prob-shared/parts";
import { draw, first, kept, last, promise } from "./table";

const [X, Y] = [(m: number) => 60 + (m - 4) * 9, (N: number) => 392 - (N - 4) * 3];
const TO = 60;
/** The marked part of the table: for each column the boxes from m to the last one. */
const FIELD = (() => {
  const m = Array.from({ length: TO - 3 }, (_, i) => i + 4);
  return `M${m.map((x) => `${X(x)} ${Y(x)}`).join("L")}L${[...m].reverse().map((x) => `${X(x)} ${Y(last(x))}`).join("L")}Z`;
})();

/** One table with the size of the box and the largest ticket: the reader chooses a true box, and draws. */
export default function OwnTable() {
  const svg = useRef<SVGSVGElement>(null);
  const [{ N, m, drawn, all, right }, put] = useState<{ N: number; m: number; drawn: number[] | null; all: number; right: number }>({ N: 40, m: 18, drawn: null, all: 0, right: 0 });
  const inside = kept(m, N);
  const again = (times: number) => {
    let [a, r, t, top] = [all, right, drawn, m];
    for (let i = 0; i < times; i++) {
      t = draw(N);
      top = t[3];
      a++;
      if (kept(top, N)) r++;
    }
    put({ N, m: top, drawn: t, all: a, right: r });
  };
  const box = (to: number) => put({ N: to, m: Math.min(m, to), drawn: null, all: 0, right: 0 });
  const ticket = (to: number) => put({ N, m: clamp(to, 4, N), drawn: null, all, right });
  return (
    <>
      <p>
        You know what nobody else knows: the box holds <Scrub value={N} min={4} max={TO} px={7} label="Tickets in the box" on={box} /> tickets. Pull the largest ticket along the row of your box, or draw four.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 450" className="art" role="group" aria-label={`Box ${N}, largest ticket ${m}, list from ${m} to ${last(m)}`}>
          <path className="pb-band" d={FIELD} />
          <path className="axis" d={`M${X(4)} ${Y(1)}H${X(TO)}M${X(3)} ${Y(4)}V${Y(125)}`} />
          {[20, 40, 60].map((x) => (
            <text key={x} x={X(x)} y={436}>
              {x}
            </text>
          ))}
          {[40, 80, 120].map((x) => (
            <text key={x} x={26} y={Y(x) + 6}>
              {x}
            </text>
          ))}
          <path className="pb-line pb-line--pale" d={`M${X(first(N))} ${Y(N)}H${X(N)}`} />
          <path className={inside ? "pb-line" : "pb-line pb-line--other"} d={`M${X(m)} ${Y(m)}V${Y(last(m))}`} />
          <path className="guide" d={`M${X(4)} ${Y(N)}H${X(TO)}`} />
          <Grip svg={svg} x={X(m)} y={Y(N)} now={m} min={4} max={N} kind={inside ? "a" : "b"} label="Largest ticket" move={(x) => ticket(Math.round((x - 60) / 9 + 4))} nudge={(d) => ticket(m + d)} />
        </svg>
        <div>
          <Say tall={14.3} narrow={19}>
            <p className="big">
              {drawn ? `Drawn: ${drawn.join(", ")}.` : `Largest ticket ${m}.`} The list goes from {m} to {last(m)}.
            </p>
            <p>
              {inside ? `Your ${N} is in it.` : `Your ${N} is not in it.`} Seen along the row: the box {N} is {first(N) === 4 ? "rejected by no ticket at all, and every list contains it." : `not rejected by the tickets from ${first(N)} to ${N}. Before the draw one of them is the largest with the chance ${dec(promise(N), 3)}.`}
            </p>
            {all > 0 && (
              <p>
                {all === 1 ? "One draw so far" : `${all} draws so far`}, and {right === all ? (all === 1 ? "its list contained" : "all lists contained") : right === 1 ? "one list contained" : `${right || "no"} lists contained`} {N}.
              </p>
            )}
          </Say>
          <p className="hands__acts">
            <button type="button" className="btn btn--primary" onClick={() => again(1)}>
              Draw four tickets
            </button>
            <button type="button" className="btn" onClick={() => again(100)}>
              A hundred draws
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
