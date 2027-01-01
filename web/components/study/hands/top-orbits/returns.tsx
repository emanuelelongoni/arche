"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { returns } from "./walk";

const TIMES: [string, number, string?][] = [
  ["³⁄₂", 3 / 2, "¹⁄₂"],
  ["⁵⁄₃", 5 / 3, "¹⁄₃"],
  ["¹⁷⁄₁₂", 17 / 12, "¹⁄₁₂"],
  ["√2", Math.SQRT2],
];
const X = (t: number) => 20 + 420 * t;

/** The lamp is back after 1 second and after b seconds. At which other times must it be there? */
export default function Returns() {
  const [i, setI] = useState(3);
  const [N, setN] = useState(1);
  const [name, b, least] = TIMES[i];
  const t = [...returns(b, N), 1];
  const gap = Math.min(...t.slice(1).map((v, j) => v - t[j]));
  const wide = Math.max(...t.slice(1).map((v, j) => v - t[j]));
  return (
    <>
      <p>The lamp is back after 1 second and after</p>
      <Choose names={TIMES.map(([s]) => s)} at={i} on={setI} label="The second time of return, in seconds" />
      <p>
        seconds. Add and take away the second time at most <Scrub value={N} min={0} max={60} px={6} label="How often the second time is used" on={setN} /> times, and whole seconds as you like.
      </p>
      <svg viewBox="0 0 460 120" className="art" role="img" aria-label={`These sums give ${t.length} marks from 0 to 1`}>
        <path className="axis" d={`M${X(0)} 70H${X(1)}`} />
        <path className="rl-b" d={t.map((v) => `M${round(X(v))} 34V70`).join("")} style={t.length > 40 ? { strokeWidth: 1 } : undefined} />
        <text x={X(0)} y={98} textAnchor="middle" style={{ fontSize: 13 }}>0</text>
        <text x={X(1)} y={98} textAnchor="middle" style={{ fontSize: 13 }}>1</text>
      </svg>
      <Said tall="10em">
        <p className="big">These sums give {t.length} different marks from 0 to 1.</p>
        <p>
          Between neighbouring marks the shortest gap is about {dec(gap, 4)}, the longest about {dec(wide, 4)}.
        </p>
        <p>{least ? (Math.abs(gap - wide) < 1e-6 && t.length === returns(b, N + 1).length + 1 ? `Larger numbers add no new marks. The marks are all multiples of ${least} from 0 to 1. The lamp may be back more often than that.` : "Go on until nothing new comes.") : N < 5 ? "Go on. Does this come to an end?" : `The longest gap becomes as short as one likes. With ${name} the marks come near every moment.`}</p>
      </Said>
    </>
  );
}
