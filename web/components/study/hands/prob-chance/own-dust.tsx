"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Say } from "../prob-shared/parts";
import { dust } from "./dust";
import "./chance.css";

const PAIRS = ["tails, tails", "tails, heads", "heads, tails", "heads, heads"];
const space = (v: bigint) => String(v).replace(/\B(?=(\d{3})+$)/g, " ");
const share = (x: number) => (x === 1 ? "1" : x === 0 ? "0" : x >= 0.0001 ? `about ${x.toFixed(4)}` : `less than ${["one in ten thousand", "one in a million", "one in a thousand million", "one in a million million"].filter((_, i) => x < [1e-4, 1e-6, 1e-9, 1e-12][i]).pop()}`);

/** Which pairs of tosses are allowed? The set of endless sequences that keep to the rule for ever, seen on the stick from 0 to 1. */
export default function OwnDust() {
  const [ok, set] = useState([true, true, false, true]);
  const [m, go] = useState(3);
  const j = ok.filter(Boolean).length;
  const X = (t: number) => 12 + 306 * t;
  return (
    <>
      <p>In every pair of tosses I allow</p>
      <div className="pc-trust" role="group" aria-label="Allowed pairs">
        {PAIRS.map((name, i) => (
          <button key={name} type="button" aria-pressed={ok[i]} onClick={() => set(ok.map((o, k) => (k === i ? !o : o)))}>
            {name}
          </button>
        ))}
      </div>
      <div className="duo">
        <svg viewBox="0 0 330 190" className="art" role="img" aria-label={`What the rule leaves of the stick after 0 to 5 pairs, with ${j} of 4 pairs allowed`}>
          {[0, 1, 2, 3, 4, 5].map((k) => (
            <g key={k}>
              {dust(ok, k).map(([a, b], i) => <rect key={i} className={k <= m ? "pc-heap" : "pc-cell"} x={X(a).toFixed(2)} y={8 + 28 * k} width={Math.max(0.7, X(b) - X(a)).toFixed(2)} height={17} />)}
            </g>
          ))}
          <text className="pc-tick" x={12} y={186}>0</text>
          <text className="pc-tick" x={318} y={186}>1</text>
        </svg>
        <Say tall={11} narrow={17.5}>
          <p>
            After <Scrub value={m} min={1} max={30} px={14} label="Number of pairs" on={go} /> {m === 1 ? "pair" : "pairs"} the rule still holds for {space(BigInt(j) ** BigInt(m))} of {space(4n ** BigInt(m))} words. The chance is {share((j / 4) ** m)}.
          </p>
          <p className="big">{j === 4 ? "Chance one, and nothing is forbidden." : j === 0 ? "Nothing is allowed, and nothing is left." : "For ever: the chance is zero."}</p>
          <p>
            {j === 4
              ? "Every sequence keeps this rule."
              : j === 0
                ? "The set is empty. This is the only way to be impossible."
                : j === 1
                  ? "Exactly one sequence keeps to the rule. It has no weight, but it is there."
                  : `At each pair one has ${j === 2 ? "two" : "three"} choices, for ever. So the sequences that keep to the rule cannot be listed. They grow more and more numerous, and weigh less and less.`}
          </p>
        </Say>
      </div>
    </>
  );
}
