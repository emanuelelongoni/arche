"use client";

import type { CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { split } from "./builds";
import { A4, D4, D6, S3, S4, at, clock, conj, generated, isNormal, type Group } from "../grp-cosets/groups";
import { El } from "../grp-cosets/parts";
import { beside, tight } from "../grp-cosets/said";
import { Raised } from "../grp-cosets/raised";

interface Given {
  g: Group;
  name: string;
  n: number[];
  h: number[];
  /** The two elements that are multiplied at the beginning. */
  two: [number, number];
}
const make = (g: Group, name: string, n: string, h: string, a: string, b: string): Given => {
  const by = (s: string) => generated(g, s.split(",").map((x) => at(g, x)));
  return { g, name, n: by(n), h: by(h), two: [at(g, a), at(g, b)] };
};
const GIVEN: Given[] = [
  make(S3, "the cycles and {e, (1 2)} in S₃", "(1 2 3)", "(1 2)", "(1 3)", "(2 3)"),
  make(D4, "turns and a reflection of a square", "r", "s", "sr", "r"),
  make(D6, "turns and a reflection of a hexagon", "r", "s", "sr", "r"),
  make(clock(12), "{0, 4, 8} and {0, 3, 6, 9} modulo 12", "4", "3", "7", "5"),
  make(A4, "V and a cycle in A₄", "(1 2)(3 4),(1 3)(2 4)", "(1 2 3)", "(1 2 4)", "(1 3 4)"),
  make(S4, "V and S₃ in S₄", "(1 2)(3 4),(1 3)(2 4)", "(1 2),(1 2 3)", "(1 4)", "(3 4)"),
];
const own = kept({ which: 0, two: GIVEN[0].two });

/** Two elements, each written as nh, and their product: what happens to the second n when h is moved past it. */
export default function Coords() {
  const { which, two } = own.use();
  const { g, n, h } = GIVEN[which];
  const [a, b] = two;
  const [[n1, h1], [n2, h2]] = [split(g, n, h, a), split(g, n, h, b)];
  const [moved, p] = [conj(g, h1, n2), g.t[a][b]];
  const [n3, h3] = split(g, n, h, p);
  const w = (...x: number[]) => beside(g, ...x);
  const e = g.names[0];
  const calm = isNormal(g, h);
  return (
    <Raised>
      <Choose names={GIVEN.map((q) => q.name)} at={which} on={(i) => own.set({ which: i, two: GIVEN[i].two })} label="N, its complement H, and the group" />
      <div className="duo">
        <div>
          <div className="ctable" role="group" aria-label="All elements, by their n and their h" style={{ "--n": h.length } as CSSProperties}>
            <i>n \ h</i>
            {h.map((y) => (
              <i key={y}>{tight(g, y)}</i>
            ))}
            {n.map((x) => [
              <i key={`n${x}`}>{tight(g, x)}</i>,
              ...h.map((y) => {
                const v = g.t[x][y];
                return <El key={v} g={g} x={v} look={v === p ? "on" : v === a || v === b ? "warm" : undefined} label={`Multiply ${g.names[b]} by ${g.names[v]} next`} on={() => own.set({ two: [b, v] })} />;
              }),
            ])}
          </div>
          <p className="lab ckey">Each element stands in the row of its n and the column of its h. Orange: the last two that you touched, multiplied in this order. Green: their product.</p>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14.5em" } as CSSProperties}>
          <p className="big">
            {w(a, b)} = {g.names[p]}
          </p>
          <p>
            {g.names[a]} has the parts {g.names[n1]} and {g.names[h1]}, and {g.names[b]} has {g.names[n2]} and {g.names[h2]}. The product has {g.names[n3]} and {g.names[h3]}.
          </p>
          <p>
            The second parts multiply: {w(h1, h2)} = {g.names[h3]}. In the first, {g.names[h1]} has to pass {g.names[n2]} {moved === n2 ? (h1 === 0 || n2 === 0 ? "(here one of the two is " + e + "), and nothing changes" : "and leaves it as it is") : `and turns it into ${g.names[moved]}`}: {w(n1, moved)} = {g.names[n3]}.
          </p>
          <p>{calm ? "Here nothing is ever changed: H is normal too, and the product is direct." : ""}</p>
        </div>
      </div>
    </Raised>
  );
}
