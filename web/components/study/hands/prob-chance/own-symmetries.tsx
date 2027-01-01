"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { gcd } from "../numbers";
import { Fr, Say } from "../prob-shared/parts";
import { ends, hour, orbits, shares, type Trust } from "./pairs";
import "./chance.css";

const NAMES: [keyof Trust, string][] = [
  ["red", "turn the red die"],
  ["green", "turn the green die"],
  ["both", "turn both as if glued, equal numbers to the same side"],
  ["swap", "exchange the two dice"],
];
const part = (o: { in: number; all: number }) => {
  const g = gcd(o.in, o.all);
  return <Fr n={o.in / g} d={o.all / g} />;
};
const NUMBERS = ["no", "one", "two", "three", "four", "five", "six"];

/** Which symmetries of two dice does the reader trust, and what do these say about the chance of a sum? */
export default function OwnSymmetries() {
  const [trust, set] = useState<Trust>({ red: false, green: false, both: false, swap: true });
  const [sum, put] = useState(7);
  const [clock, round] = useState(false);
  const of = orbits(trust);
  const s = shares(of, sum, clock);
  const { low, high } = ends(s);
  const known = s[low].in * s[high].all === s[high].in * s[low].all;
  const k = s.length;
  const what = clock ? "hour" : "sum";
  return (
    <>
      <p>I trust that it makes no difference if I</p>
      <div className="pc-trust" role="group" aria-label="Symmetries that you trust">
        {NAMES.map(([key, name]) => (
          <button key={key} type="button" aria-pressed={trust[key]} onClick={() => set({ ...trust, [key]: !trust[key] })}>
            {name}
          </button>
        ))}
      </div>
      <Choose
        names={["add", "add round the clock"]}
        at={clock ? 1 : 0}
        on={(i) => {
          if (clock === (i === 1)) return;
          round(i === 1);
          put(i ? hour(sum) : sum === 1 ? 7 : sum);
        }}
        label="How to add"
      />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art pc-square" role="img" aria-label={`The 36 outcomes in ${k} ${k === 1 ? "orbit" : "orbits"}. ${known ? `The ${what} ${sum} takes ${s[low].in} of ${s[low].all} everywhere.` : `The share of the ${what} ${sum} goes from ${s[low].in} of ${s[low].all} to ${s[high].in} of ${s[high].all}.`}`}>
          {of.map((o, x) => {
            const [r, g] = [Math.floor(x / 6), x % 6];
            const kind = known ? "pc-cell" : o === high ? "pc-cell pc-cell--high" : o === low ? "pc-cell pc-cell--low" : "pc-cell";
            return (
              <g key={x}>
                <rect className={kind} x={36 + 43 * r} y={221 - 43 * g} width={39} height={39} rx={5} />
                {(clock ? hour(r + g + 2) : r + g + 2) === sum && <circle className="pc-dot" cx={55.5 + 43 * r} cy={240.5 - 43 * g} r={7} />}
              </g>
            );
          })}
          {[1, 2, 3, 4, 5, 6].map((i) => (
            <g key={i} className="pc-axis">
              <text x={55.5 + 43 * (i - 1)} y={280}>{i}</text>
              <text x={20} y={246 - 43 * (i - 1)}>{i}</text>
            </g>
          ))}
          <text className="pc-name pc-name--end" x={294} y={297}>red</text>
          <text className="pc-name" x={-4} y={10}>green</text>
        </svg>
        <Say tall={11.5} narrow={17}>
          <p>
            A dot marks a throw with this {what}. How likely is the {what} <Scrub value={sum} min={clock ? 1 : 2} max={clock ? 6 : 12} px={18} label={`The ${what}`} on={put} />?
          </p>
          <p className="big">
            {known ? (
              <>Exactly {part(s[low])}.</>
            ) : (
              <>
                Anything from {part(s[low])} to {part(s[high])}.
              </>
            )}
          </p>
          <p>
            {k === 36
              ? "You trust no symmetry, so every outcome is an orbit of its own. The weights are completely free."
              : k === 1
                ? `There is one orbit. All 36 outcomes are equally likely, and every ${what} has a known chance.`
                : known
                  ? `There are ${k} orbits, and you do not know how likely each is. But the ${what} takes the same share of all of them.`
                  : `There are ${k} orbits. The ${what} takes the largest share in the dark one, ${s[high].in} of ${s[high].all}, and the smallest in the ${s.filter((o) => o.in * s[low].all === s[low].in * o.all).length > 1 ? "outlined one, among others" : "outlined one"}, ${s[low].in} of ${s[low].all}.`}
          </p>
          {trust.both && !trust.red && !trust.green && <p>Equal numbers, opposite ones (their sum is 7), numbers on sides that share an edge: the glued dice keep these {NUMBERS[3]} apart.</p>}
        </Say>
      </div>
    </>
  );
}
