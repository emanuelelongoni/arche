"use client";

import { useMemo, useState } from "react";
import { Choose, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { reach } from "./order";
import "../top-limits/opens.css";
import "./filters.css";

const MORE = [10, 100, 1000, 10000, 100000];
const [W, S] = [640, 88];
const X = (v: number) => clamp(120 + v * S, 0, W);

/** The reader names a finite set of terms, and the page adds further terms of one sign. Do the finite sums settle down? */
export default function OwnSum() {
  const [tenths, power] = useState(10);
  const [signs, sign] = useState(1);
  const [m, first] = useState(8);
  const [k, more] = useState(1);
  const p = tenths / 10;
  const { sum, up, down } = useMemo(() => reach(p, signs === 1, m, MORE[k]), [p, signs, m, k]);
  const fine = p > 1;
  return (
    <>
      <p>
        The terms are 1/n<sup>p</sup> for n = 1, 2, 3, …, with p = <Scrub value={tenths} min={5} max={30} px={12} label="The exponent p, in tenths" show={(v) => dec(v / 10, 1)} on={power} />, and with the signs
      </p>
      <Choose names={["+ + + + …", "+ − + − …"]} at={signs} on={sign} label="The signs" />
      <p>
        You name the first <Scrub value={m} min={1} max={60} px={9} label="How many terms you name" on={first} /> terms. I may add any of the next
      </p>
      <Choose names={["10", "100", "1000", "10,000", "100,000"]} at={k} on={more} label="From how many further terms" />
      <svg viewBox={`0 0 ${W} 104`} className="art" role="img" aria-label="Your sum, and how far further terms can move it">
        <path className="axis" d={`M0 40H${W}`} />
        <path className="reach reach--down" d={`M${X(sum + down)} 40H${X(sum)}`} />
        <path className="reach reach--up" d={`M${X(sum)} 40H${X(sum + up)}`} />
        <path className="graph" d={`M${X(sum)} 22V58`} />
        {[0, 1, 2, 3, 4, 5].map((v) => (
          <text key={v} x={X(v)} y={86}>
            {v}
          </text>
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        <p className="big">
          Your sum is {dec(sum, 3)}. I can bring it to {signs ? `${dec(sum + down, 3)} or to ${dec(sum + up, 3)}` : dec(sum + up, 3)}.
        </p>
        <p>
          {fine
            ? "If you name more terms, I can do less, however many further terms I may use. So the finite sums settle down, and there is an unordered sum."
            : "However many terms you name, with enough further ones of one sign I can move the sum as far as I like. So there is no unordered sum."}
        </p>
        <p>
          {signs
            ? fine
              ? "The absolute values have bounded sums. The series has the same sum, in any order."
              : "The series has a sum all the same, if one adds in the given order only."
            : fine
              ? "All terms are positive, and their finite sums are bounded."
              : "All terms are positive, and their finite sums are not bounded. The series has no sum either."}
        </p>
      </div>
    </>
  );
}
