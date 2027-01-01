"use client";

import { useState } from "react";
import { QUESTIONS, rows } from "./sorted";
import "./questions.css";

const [LEFT, W, LAST] = [96, 500, 700];
// The number n stands at a place that tends to the right end.
const X = (n: number) => LEFT + W * (1 - 14 / (n + 13));

/** The numbers, sorted by their answers to the chosen questions, with one new point behind each list of answers that occurs for ever. */
export default function Questions() {
  const [asked, setAsked] = useState([0]);
  const all = rows(asked, LAST);
  const step = Math.min(80, 270 / all.length);
  const top = 152 - (step * (all.length - 1)) / 2;
  const need = all.filter((r) => r.endless).length;
  const idle = asked.includes(3);
  return (
    <>
      <p>Choose the questions that are to have an answer at each new point. Numbers with the same answers stand in one row.</p>
      <div className="choose" role="group" aria-label="The questions">
        {QUESTIONS.map((q, i) => (
          <button key={q.name} type="button" aria-pressed={asked.includes(i)} onClick={() => setAsked(asked.includes(i) ? asked.filter((j) => j !== i) : [...asked, i].sort())}>
            {q.name}
          </button>
        ))}
      </div>
      <svg viewBox="0 0 640 304" className="art questions" role="img" aria-label={`${all.length} rows of numbers, ${need} of them endless, each with a new point at its end`}>
        {all.map((r, i) => {
          const y = top + step * i;
          return (
            <g key={r.key}>
              <text x={LEFT - 22} y={y + 5} textAnchor="end">
                {r.key.split("").join(" ")}
              </text>
              {r.ns.map((n) => (
                <circle key={n} className="number" cx={X(n)} cy={y} r={3} />
              ))}
              {r.endless && <circle className="new" cx={LEFT + W + 10} cy={y} r={6} />}
            </g>
          );
        })}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        <p className="big">{need === 1 ? "One new point is enough." : `${need} new points are needed.`}</p>
        <p>{asked.length === 0 ? "Nothing is asked, so all numbers may go to the same new point." : idle ? "The question about 20 needs no further point. From 20 on the answer is always no." : "Each list of answers that occurs again and again needs a new point of its own."}</p>
      </div>
    </>
  );
}
