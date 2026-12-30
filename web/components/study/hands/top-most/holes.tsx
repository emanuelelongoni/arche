"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { GOALS, member, terms } from "./climbs";

const COUNT = 9;
const [L, W, H, FOOT] = [40, 98, 170, 196];

/** Two neighbours in a sequence of irrational numbers, and what each of the first walls adds to their distance. */
export default function Holes() {
  const [at, setAt] = useState(0);
  const [k, setK] = useState(0);
  const goal = GOALS[at];
  const [x, y] = [member(goal, k), member(goal, k + 1)];
  const list = terms(x, y, COUNT);
  const sum = y - x + list.reduce((s, t) => s + t.weight * t.jump, 0);
  const own = list.findIndex((t) => Math.abs(t.p / t.q - goal.x) < 1e-9);
  return (
    <>
      <Choose names={GOALS.map((g) => g.name)} at={at} on={setAt} label="Where the sequence runs" />
      <p>
        A sequence of irrational numbers runs to {goal.name}, and at each step half of the way is left. Go to step <Scrub value={k} min={0} max={24} px={14} label="The step of the sequence" on={setK} />.
      </p>
      <svg viewBox="0 0 960 250" className="art" role="img" aria-label={`What the first ${COUNT} walls add to the distance of two neighbours at step ${k}`}>
        <path className="axis" d={`M${L} ${FOOT}H930`} />
        {list.map((t, i) => {
          const full = H * Math.sqrt(t.weight * 2);
          const part = full * t.jump;
          const mid = L + W * (i + 0.5);
          return (
            <g key={i}>
              <rect className="rl-thin" x={mid - 30} y={round(FOOT - full)} width={60} height={round(full)} />
              <rect className={i === own ? "rl-wash--b" : "rl-wash"} x={mid - 30} y={round(FOOT - part)} width={60} height={round(part)} />
              <text x={mid} y={FOOT + 36}>
                {t.q === 1 ? t.p : `${t.p}/${t.q}`}
              </text>
            </g>
          );
        })}
      </svg>
      <Said tall="7.5em">
        <p className="big">
          Usual distance of the two neighbours: {(y - x).toFixed(y - x < 0.0001 ? 9 : 5)}. With these {COUNT} walls: about {sum.toFixed(4)}. All the later walls together add at most 1/{2 ** COUNT}.
        </p>
        <p>
          {k < 8
            ? "Each frame shows how much a wall can add at most, and the filled part how much it does add. Go on."
            : goal.hole
              ? `Of the walls shown here all have become quiet but one. The wall at ${goal.x === 0.5 ? "1/2" : "2/3"} adds its full share at every step, 1 part in ${2 ** (own + 1)}. So the sequence does not come together.`
              : "Each single wall becomes quiet sooner or later. The sequence comes together, and its limit has not been taken away."}
        </p>
      </Said>
      <p className="lab">The walls stand in the order of the list, which begins here with fractions from 0 to 1. All the others, below 0 and above 1 too, have their places later. So that the later ones can be seen, their frames are drawn higher than their weights allow.</p>
    </>
  );
}
