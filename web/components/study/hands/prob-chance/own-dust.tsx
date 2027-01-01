"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { Say } from "../prob-shared/parts";
import { blocks, dust, weight } from "./dust";
import "./chance.css";

const PAIRS = ["tails, tails", "tails, heads", "heads, tails", "heads, heads"];
/** More blocks than four take away less than a fortieth, in gaps that are too narrow to be drawn. */
const LONG = [0, 1, 2, 3, 4].map(blocks);
const space = (v: bigint) => String(v).replace(/\B(?=(\d{3})+$)/g, " ");
const share = (x: number) => (x === 1 ? "1" : x === 0 ? "0" : x >= 0.0001 ? `about ${x.toFixed(4)}` : `less than ${["one in ten thousand", "one in a million", "one in a thousand million", "one in a million million"].filter((_, i) => x < [1e-4, 1e-6, 1e-9, 1e-12][i]).pop()}`);

/** What is allowed? The set of endless sequences that keep to the rule for ever, seen on the stick from 0 to 1. */
export default function OwnDust() {
  const [long, turn] = useState(false);
  const [ok, set] = useState([true, true, false, true]);
  const [m, go] = useState(3);
  const j = ok.filter(Boolean).length;
  const X = (t: number) => 12 + 306 * t;
  const rows = long ? LONG : [0, 1, 2, 3, 4, 5].map((k) => dust(ok, k));
  const count = <Scrub value={m} min={1} max={30} px={14} label={long ? "Number of blocks" : "Number of pairs"} on={go} />;
  return (
    <>
      <Choose names={["pairs", "longer and longer blocks"]} at={long ? 1 : 0} on={(i) => turn(i === 1)} label="How the tosses are cut" />
      {long ? (
        <p>The blocks have the lengths 2, 3, 4, 5 and so on. Every block is allowed that is not heads only.</p>
      ) : (
        <>
          <p>In every pair of tosses I allow</p>
          <div className="pc-trust" role="group" aria-label="Allowed pairs">
            {PAIRS.map((name, i) => (
              <button key={name} type="button" aria-pressed={ok[i]} onClick={() => set(ok.map((o, k) => (k === i ? !o : o)))}>
                {name}
              </button>
            ))}
          </div>
        </>
      )}
      <div className="duo">
        <svg viewBox="0 0 330 190" className="art" role="img" aria-label={long ? "What the rule leaves of the stick after 0 to 4 blocks" : `What the rule leaves of the stick after 0 to 5 pairs, with ${j} of 4 pairs allowed`}>
          {rows.map((row, k) => (
            <g key={k}>
              {row.map(([a, b], i) => <rect key={i} className={k <= m ? "pc-heap" : "pc-cell"} x={X(a).toFixed(3)} y={8 + 28 * k} width={Math.max(long ? 0 : 0.7, X(b) - X(a)).toFixed(3)} height={17} />)}
            </g>
          ))}
          <text className="pc-tick" x={12} y={186}>0</text>
          <text className="pc-tick" x={318} y={186}>1</text>
        </svg>
        {long ? (
          <Say tall={11} narrow={17.5}>
            <p>
              After {count} {m === 1 ? "block" : "blocks"} the rule still holds with the chance {m === 1 ? "0.75" : `about ${dec(weight(m), 4)}`}.
            </p>
            <p className="big">For ever: the chance is more than one half.</p>
            <p>Each block takes something away, without end. But it takes a quarter of what is left, then an eighth, then a sixteenth. However many blocks you ask for, more than a half remains.</p>
          </Say>
        ) : (
          <Say tall={11} narrow={17.5}>
            <p>
              After {count} {m === 1 ? "pair" : "pairs"} the rule still holds for {space(BigInt(j) ** BigInt(m))} of {space(4n ** BigInt(m))} words. The chance is {share((j / 4) ** m)}.
            </p>
            <p className="big">{j === 4 ? "Chance one, and nothing is forbidden." : j === 0 ? "Nothing is allowed, and nothing is left." : "For ever: the chance is zero."}</p>
            <p>
              {j === 4
                ? "Every sequence keeps this rule."
                : j === 0
                  ? "The set is empty. Only this is truly impossible."
                  : j === 1
                    ? "Exactly one sequence keeps to the rule. It has no weight, but it is there."
                    : `At each pair one has ${j === 2 ? "two" : "three"} choices, for ever. So the sequences that keep to the rule cannot be listed. The words that are left grow more and more numerous, and weigh less and less.`}
            </p>
          </Say>
        )}
      </div>
    </>
  );
}
