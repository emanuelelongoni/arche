"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { SETS, boxes, known, unseen, unweighed } from "./boxes";
import "./weigh.css";

const GIVEN = [
  { name: "1, 2 and 2, 3", sets: [0b0011, 0b0110] },
  { name: "with the common part", sets: [0b0011, 0b0110, 0b0010] },
  { name: "the first with each other one", sets: [0b0011, 0b0101, 0b1001] },
  { name: "one pair", sets: [0b0011] },
];
const same = (a: number[], b: number[]) => a.length === b.length && a.every((x) => b.includes(x));
const name = (s: number) => {
  const b = boxes(s).map((i) => i + 1);
  return b.length === 1 ? `box ${b[0]}` : `boxes ${b.slice(0, -1).join(", ")} and ${b.at(-1)}`;
};

const Crates = ({ fill, y, says }: { fill: number[]; y: number; says: string }) => (
  <g>
    {fill.map((v, i) => (
      <g key={i}>
        <rect className="sand" x={20 + i * 92} y={y + 92 - v * 160} width={76} height={v * 160} />
        <path className="crate" d={`M${20 + i * 92} ${y}v92h76v-92`} />
      </g>
    ))}
    <text x={204} y={y + 114}>
      {says}
    </text>
  </g>
);

/** The reader chooses what goes on the scales. The page says which sets of boxes are known then, and shows two fillings that the scales cannot tell apart. */
export default function Weigh() {
  const [sets, setSets] = useState(GIVEN[0].sets);
  const move = unseen(sets);
  const fill = (d: number) => [0, 1, 2, 3].map((i) => 0.25 + (move ? d * 0.25 * move[i] : 0));
  const pair = unweighed(sets);
  const all = !move;
  const free = SETS.filter((s) => !known(sets, s)).length;
  return (
    <>
      <p>The four boxes hold one kilogram together. Touch a set of boxes to weigh it, or to take it off again. Light green sets are known without being weighed.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.sets, sets))} on={(i) => setSets(GIVEN[i].sets)} label="Weighings to begin with" />
      <div className="duo">
        <div className="weigh">
          {[1, 2, 3].map((n) => (
            <div key={n}>
              {SETS.filter((s) => boxes(s).length === n).map((s) => (
                <button key={s} type="button" aria-pressed={sets.includes(s)} data-known={known(sets, s) || undefined} aria-label={`Weigh ${name(s)}${!sets.includes(s) && known(sets, s) ? ", already known" : ""}`} onClick={() => setSets(sets.includes(s) ? sets.filter((x) => x !== s) : [...sets, s])}>
                  {[0, 1, 2, 3].map((i) => (
                    <i key={i} data-in={(s >> i) & 1 || undefined} />
                  ))}
                </button>
              ))}
            </div>
          ))}
        </div>
        <svg viewBox="0 0 408 250" className="art art--square" role="img" aria-label={all ? "Only one filling belongs to the weights" : "Two different fillings with the same weights"}>
          <Crates fill={fill(1)} y={4} says={all ? "a quarter in each" : "one filling"} />
          <Crates fill={fill(-1)} y={130} says={all ? "and no other filling" : "another one, with the same weights"} />
        </svg>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em", "--say-narrow": "11.5em" } as React.CSSProperties}>
        <p className="big">{all ? "Your weighings decide everything." : free === 14 ? "All 14 sets stay unknown." : `${free} of the 14 sets stay unknown.`}</p>
        <p>
          {pair
            ? `You have weighed ${name(pair[0])}, and ${name(pair[1])}. What they have in common, ${name(pair[0] & pair[1])}, was not weighed${all ? ", but here it can be calculated from the other weights." : known(sets, pair[0] & pair[1]) ? ", but it can be calculated." : ", and nobody can calculate it."}`
            : sets.length
              ? `With any two sets you have weighed what they have in common, or they have nothing in common. So all that can be made from your sets is known.${all ? "" : " What is still unknown cannot be made from them."}`
              : "Nothing is weighed except all four boxes together."}
        </p>
      </div>
    </>
  );
}
