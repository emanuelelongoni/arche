"use client";

import { useState } from "react";
import { Boxes, Pick, listed } from "../grp-shared/board";
import { alternating, classes, dihedral, isSubgroup, mul, order, quaternions, sorted, symmetric } from "../grp-shared/groups";

const GROUPS = [alternating(4, "A₄"), symmetric(3, "S₃"), dihedral(4, "D₄"), quaternions(), symmetric(4, "S₄"), alternating(5, "A₅")];
const ALL = GROUPS.map((g) => classes(g).sort((a, b) => a.length - b.length || a[0] - b[0]));
/** Whether everything that comes with e in some classes is again in them, and if not, a product that leaves them. */
export function leaves(which: number, taken: number[]) {
  const g = GROUPS[which];
  const n = sorted(taken.flatMap((i) => ALL[which][i]));
  if (isSubgroup(g, n)) return null;
  for (const a of n) for (const b of n) if (!n.includes(mul(g, a, b))) return [a, b, mul(g, a, b)];
  return null;
}

/** A normal subgroup, put together from whole classes. */
export default function OwnClasses() {
  const [{ g: at, taken }, put] = useState({ g: 0, taken: [0, 2] });
  const [g, all] = [GROUPS[at], ALL[at]];
  const size = taken.reduce((n, i) => n + all[i].length, 0);
  const whole = order(g);
  const out = leaves(at, taken);
  const sum = taken.map((i) => all[i].length).join(" + ");
  const big = whole > 24;
  return (
    <>
      <p>Press the head of a class to take it in, or to leave it out. The class of {g.names[0]} is always in.</p>
      <Pick what="The group" names={GROUPS.map((x) => x.name)} at={at} on={(i) => put({ g: i, taken: [0, 1] })} label="Which group" />
      <div className="duo duo--top">
        <Boxes
          g={g}
          sets={big ? all.map((c) => c.slice(0, 1)) : all}
          label="The classes"
          head={(i) => `${taken.includes(i) ? "in" : "out"}, ${all[i].length}${big && all[i].length > 1 ? ", such as" : ""}`}
          tone={(i) => (taken.includes(i) ? "on" : undefined)}
          mark={(_, i) => (taken.includes(i) ? "on" : undefined)}
          onBox={(i) => i && put({ g: at, taken: taken.includes(i) ? taken.filter((j) => j !== i) : [...taken, i].sort((a, b) => a - b) })}
        />
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">
            {taken.length > 1 ? `${sum} = ${size}` : "1"}. {size === whole ? "This is the whole group." : whole % size ? `It does not divide ${whole}.` : out ? `It divides ${whole}, and still it is no subgroup.` : size === 1 ? `This is {${g.names[0]}}.` : "A normal subgroup."}
          </p>
          <p>
            {size === whole
              ? "It is normal in itself, of course."
              : whole % size
                ? "So no subgroup consists of these classes, and nothing has to be multiplied to know it."
                : out
                  ? `${g.names[out[0]]} times ${g.names[out[1]]} is ${g.names[out[2]]}, and this lies outside. A sum that fits is only a candidate.`
                  : size === 1
                    ? "Take in another class."
                    : `It is ${listed(taken.map((i) => (all[i].length === 1 ? g.names[all[i][0]] : big ? `the class of ${g.names[all[i][0]]}` : `the ${all[i].length} of ${g.names[all[i][0]]}`)))}. Every product stays inside.`}
          </p>
        </div>
      </div>
    </>
  );
}
