"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { CLASSES } from "./solids";
import "./solids.css";

/** Put classes together with the identity, and see whether the number divides the order of the group. */
export default function Sums() {
  const [i, go] = useState(0);
  const [taken, take] = useState<number[]>([]);
  const [found, find] = useState<number[]>([1]);
  const g = CLASSES[i];
  const count = (t: number[]) => 1 + t.reduce((s, j) => s + g.classes[j].size, 0);
  const sum = count(taken);
  const touch = (j: number) => {
    const next = taken.includes(j) ? taken.filter((k) => k !== j) : [...taken, j].sort();
    take(next);
    const n = count(next);
    if (g.order % n === 0 && !found.includes(n)) find([...found, n].sort((a, b) => a - b));
  };
  return (
    <>
      <Choose names={CLASSES.map((x) => x.name)} at={i} on={(j) => (go(j), take([]), find([1]))} label="Solid" />
      <p>The identity is always in. Add whole classes.</p>
      <div className="choose" role="group" aria-label="Classes">
        {g.classes.map((c, j) => (
          <button key={c.name} type="button" aria-pressed={taken.includes(j)} onClick={() => touch(j)}>
            {c.size} {c.name}
          </button>
        ))}
      </div>
      <svg viewBox="0 0 480 62" className="art sums" role="img" aria-label={`${sum} of ${g.order} turns`}>
        <rect className="all" x={10} y={16} width={460} height={30} rx={8} />
        {[{ size: 1, on: true }, ...g.classes.map((c, j) => ({ size: c.size, on: taken.includes(j) }))].map((c, k, all) => {
          const before = all.slice(0, k).reduce((s, x) => s + (x.on ? x.size : 0), 0);
          return c.on && <rect key={k} className={k % 2 ? "part part--odd" : "part"} x={10 + (460 * before) / g.order} y={16} width={(460 * c.size) / g.order} height={30} />;
        })}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
        <p>
          {taken.length === 0 ? "1" : ["1", ...taken.map((j) => g.classes[j].size)].join(" + ") + ` = ${sum}`}. {g.order % sum ? `This does not divide ${g.order}.` : `This divides ${g.order}.`} {g.order % sum === 0 && (sum === 1 ? "But it is only the identity." : sum === g.order ? "But these are all turns." : "So there may be a normal subgroup here.")}
        </p>
        {found.length > 0 && <p>Divisors that you have met: {found.join(", ")}.</p>}
      </div>
    </>
  );
}
