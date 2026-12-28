"use client";

import { useState } from "react";
import { Chip, Pick } from "../grp-shared/board";
import { alternating, conj, cyclic, dihedral, isNormal, mul, order, symmetric } from "../grp-shared/groups";
import { sylows } from "./sylow";
import "./own-grid.css";

const GROUPS = [symmetric(3, "S₃"), cyclic(6, "C₆"), alternating(4, "A₄"), dihedral(6, "D₆"), cyclic(12, "C₁₂")];

/** Every element as a product xy of its parts at two primes, and whether the parts change places. */
export default function OwnGrid() {
  const [{ at, x, y }, put] = useState({ at: 0, x: 1, y: 1 });
  const g = GROUPS[at];
  const [P, Q] = [sylows(g, 2)[0], sylows(g, 3)[0]];
  const [a, b] = [P[x], Q[y]];
  const good = (u: number, v: number) => mul(g, u, v) === mul(g, v, u);
  const many = P.flatMap((u) => Q.filter((v) => good(u, v))).length;
  const [np, nq] = [isNormal(g, P), isNormal(g, Q)];
  const [u1, v1] = [a || P[1], b || Q[1]];
  const bracket = mul(g, a, b, g.inv[a], g.inv[b]);
  return (
    <>
      <p>P and Q are Sylow subgroups for 2 and for 3. In the row of x and the column of y stands xy. Press a place.</p>
      <Pick what="The group" names={GROUPS.map((k) => k.name)} at={at} on={(i) => put({ at: i, x: 1, y: 1 })} label="Which group" />
      <div className="duo duo--top">
        <div className="xygrid" style={{ gridTemplateColumns: "auto repeat(3, minmax(0, 1fr))" }} role="group" aria-label="The products xy">
          <span />
          {Q.map((v) => (
            <span key={v} className="xygrid__name">
              {g.names[v]}
            </span>
          ))}
          {P.flatMap((u, i) => [
            <span key={u} className="xygrid__name">
              {g.names[u]}
            </span>,
            ...Q.map((v, j) => <Chip key={`${u},${v}`} name={g.names[mul(g, u, v)]} label={`${g.names[u]} times ${g.names[v]}`} mark={good(u, v) ? "on" : undefined} now={i === x && j === y} on={() => put({ at, x: i, y: j })} />),
          ])}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{good(a, b) ? `${g.names[a]} and ${g.names[b]} change places.` : `xy = ${g.names[mul(g, a, b)]}, but yx = ${g.names[mul(g, b, a)]}.`}</p>
          <p>
            {good(a, b)
              ? a && b
                ? "In either order the product is the same."
                : "One of them is e, and that commutes with everything."
              : `xyx⁻¹y⁻¹ is ${g.names[bracket]}. ${nq ? `As Q is normal, it lies in Q${np ? "" : ". P is not normal, and it does not lie in P"}.` : np ? "As P is normal, it lies in P. Q is not normal, and it does not lie in Q." : "Neither is normal."}`}
          </p>
          <p>
            {many === order(g)
              ? `All ${many} places are green. Both P and Q are normal, and ${g.name} is their product.`
              : `Every element of ${g.name} stands here once, and still only ${many} of the ${order(g)} places are green. ${nq ? `P acts on Q: ${g.names[u1]} carries ${g.names[Q[1]]} to ${g.names[conj(g, u1, Q[1])]}.` : `Q acts on P: ${g.names[v1]} carries ${g.names[P[1]]} to ${g.names[conj(g, v1, P[1])]}.`}`}
          </p>
        </div>
      </div>
    </>
  );
}
