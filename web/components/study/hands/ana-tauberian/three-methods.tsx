"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { averages, hump, powers } from "./values";
import "./values.css";

const [L, S, M, U] = [50, 880, 200, 85]; // heights from -2 to 2
const Y = (v: number) => M - v * U;
const NAMES = ["averages", "powers", "the hump that walks"];
const ENDS = ["40 partial sums", "x = 1", "t = 6"];

/** The reader chooses z. Which of three methods finds the number that the rules want for 1 + z + z² + ...? */
export default function ThreeMethods() {
  const [half, set] = useState(-2);
  const [i, setI] = useState(0);
  const z = half / 2;
  const goal = 1 / (1 - z);
  const line: string[] = [];
  let pen = "M";
  const add = (u: number, v: number | null) => {
    if (v === null || Math.abs(v) > 2.25) return void (pen = "M");
    line.push(`${pen}${(L + u * S).toFixed(1)} ${Y(v).toFixed(1)}`);
    pen = "L";
  };
  if (i === 0) for (let n = 1; n <= 40; n++) add(n / 40, averages(z, n));
  else for (let k = 0; k <= 400; k++) add(k / 400, i === 1 ? powers(z, k / 400) : hump(z, (6 * k) / 400));
  const found = i === 2 ? true : z >= -1;
  const terms = [1, z, z * z, z ** 3].map((v, k) => (k ? (v < 0 ? " − " : " + ") : "") + dec(Math.abs(v), Math.abs(v) % 1 ? (v * 4) % 1 ? 3 : 2 : 0)).join("");
  return (
    <>
      <p>
        Take 1 + <i>z</i> + <i>z</i>² + ⋯ with <i>z</i> = <Scrub value={half} min={-10} max={1} px={24} label="The number z, in halves" show={(v) => dec(v / 2, v % 2 ? 1 : 0)} on={set} />
      </p>
      <Choose names={NAMES} at={i} on={setI} label="The method" />
      <svg viewBox="0 0 960 420" className="art" role="img" aria-label={`What ${NAMES[i]} give, and the number ${dec(goal, 3)} that the rules want`}>
        <path className="axis" d={`M${L} ${Y(0)}H${L + S}M${L} 10V390`} />
        <path className="goal" d={`M${L} ${Y(goal)}H${L + S}`} />
        <path className="hop hop-a" d={line.join("")} />
        {i === 0 && line.map((d, k) => {
          const [x, y] = d.slice(1).split(" ");
          return <circle key={k} className="dot-a" cx={x} cy={y} r={3.5} />;
        })}
        <text x={L - 12} y={Y(0) + 6} textAnchor="end">0</text>
        <text x={L - 12} y={Y(1) + 6} textAnchor="end">1</text>
        <text x={L + S - 50} y={414} textAnchor="middle">{ENDS[i]}</text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.5em" } as React.CSSProperties}>
        <p>The series is {terms}{z < 0 ? " + ⋯" : " + ⋯"}, and the rules want {dec(goal, 3)}, the dark line.</p>
        <p className="big">{found ? `${["The averages go", "The powers go", "The hump goes"][i]} there.` : `${["The averages do", "The powers do"][i]} not find it.`}</p>
        <p>
          {Math.abs(z) < 1
            ? "This series has a value, and all three keep it."
            : z === -1
              ? "This is the lamp. All three agree on one half."
              : i === 0
                ? "They swing to both sides, wider and wider."
                : i === 1
                  ? `The power series has a value only up to ${dec(-1 / z, 2)}, and there the line ends. So x cannot go to 1.`
                  : "The partial sums swing wider and wider, but under a hump that is smooth and broad they cancel."}
        </p>
      </div>
    </>
  );
}
