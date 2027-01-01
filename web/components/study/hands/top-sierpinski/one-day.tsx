"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import "../top-limits/opens.css";

const ASK = [
  { name: "x > 0", holds: (x: number) => x > 0, day: (x: number) => Math.ceil(Math.log2(1 / x)) },
  { name: "x = 0", holds: (x: number) => x === 0, day: () => Infinity },
  { name: "x ≠ 0", holds: (x: number) => x !== 0, day: (x: number) => Math.ceil(Math.log2(1 / Math.abs(x))) },
];
const [W, S] = [640, 280];

/** The number x, known to the reader alone, and the interval that is measured on a day: from x − 1/2ⁿ to x + 1/2ⁿ. */
export default function OneDay() {
  const [cents, set] = useState(12);
  const [day, go] = useState(1);
  const [at, ask] = useState(0);
  const x = cents / 100;
  const { holds, day: first } = ASK[at];
  const r = 1 / 2 ** day;
  const known = holds(x) ? Math.max(1, first(x)) : null;
  const sure = known !== null && day >= known;
  // The other side can be heard as well: that the property fails.
  const refuted = !holds(x) && (at === 1 ? r <= Math.abs(x) : at === 0 ? x < 0 && r <= -x : false);
  const X = (v: number) => W / 2 + v * S;
  const [a, b] = [Math.max(X(x - r), 0), Math.min(X(x + r), W)];
  return (
    <>
      <p>
        Only you know that x is <Scrub value={cents} min={-90} max={90} px={5} label="The number x, in hundredths" show={(v) => dec(v / 100)} on={set} />. On day n the measurement says: x lies less than 1/2<sup>n</sup> away from here. It is day <Scrub value={day} min={1} max={12} px={18} label="The day" on={go} />.
      </p>
      <Choose names={ASK.map((q) => `Is ${q.name}?`)} at={at} on={ask} label="The question" />
      <svg viewBox={`0 0 ${W} 90`} className="art" role="img" aria-label={`The measurement of day ${day}`}>
        <path className="axis" d={`M0 40H${W}`} />
        <path className="axis" d={`M${X(0)} 26V54`} />
        <path className="landing" d={`M${a} 40H${b}`} />
        <text x={X(0)} y={82}>
          0
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.5em" } as React.CSSProperties}>
        <p className="big">{sure ? "Now you know it: yes." : refuted ? "Now you know it: no." : "It may be so, and it may not."}</p>
        <p>
          {sure
            ? `All numbers in the interval of day ${day} have the property. The first such day was day ${known}, and the nearer x is to 0, the later it comes.`
            : known !== null && known < Infinity
              ? `It is true. The interval still contains numbers for which it is false. Wait until day ${known}.`
              : known === Infinity
                ? "It is true, and no day will confirm it. Every interval around 0 contains other numbers."
                : refuted
                  ? `No number in the interval of day ${day} has the property.`
                  : x === 0
                    ? "It is false, and no day will tell you so. Every interval around 0 contains numbers for which it is true."
                    : "It is false, and one day the interval will be short enough to show it."}
        </p>
      </div>
    </>
  );
}
