"use client";

import type { CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { centraliser } from "./carried";
import { D4, D6, Q8, S3, all, at, clock, generated, leftCosets, order, type Group } from "./groups";
import { El, Pieces } from "./parts";
import { and, count, list, sup } from "./said";
import { gcd } from "./whole";
import { Raised } from "./raised";

const [C4, C12] = [clock(4), clock(12)];
const centre = (g: Group) => centraliser(g, all(g));
const CENTRES: { g: Group; name: string; n: number[]; x: number }[] = [
  { g: D4, name: "symmetries of a square", n: centre(D4), x: at(D4, "r") },
  { g: Q8, name: "±1, ±i, ±j, ±k", n: centre(Q8), x: at(Q8, "i") },
  { g: D6, name: "symmetries of a hexagon", n: centre(D6), x: at(D6, "s") },
];
const ORDERS: typeof CENTRES = [
  { g: C4, name: "{0, 2} modulo 4", n: [0, 2], x: 1 },
  { g: C12, name: "{0, 4, 8} modulo 12", n: [0, 4, 8], x: 1 },
  { g: C12, name: "{0, 6} modulo 12", n: [0, 6], x: 2 },
  { g: S3, name: "the cycles in S₃", n: generated(S3, [at(S3, "(1 2 3)")]), x: at(S3, "(1 2)") },
  { g: D6, name: "the turns of order 1 and 3 of a hexagon", n: generated(D6, [at(D6, "r²")]), x: at(D6, "r") },
  { g: Q8, name: "{1, −1} in Q₈", n: [0, 4], x: at(Q8, "i") },
];
const own = { centre: kept({ which: 0, x: CENTRES[0].x }), orders: kept({ which: 1, x: ORDERS[1].x }) };

/** From N and G/N back to G: how much one element fills together with the centre (`centre`), or the orders of the members of a coset (`orders`). */
export default function Climb({ show = "centre" }: { show?: "centre" | "orders" }) {
  const [given, mine] = show === "centre" ? [CENTRES, own.centre] : [ORDERS, own.orders];
  const { which, x } = mine.use();
  const { g, n } = given[which];
  const cosets = leftCosets(g, n);
  const coset = cosets.find((c) => c.includes(x))!;
  const span = generated(g, [...n, x]);
  let [k, p] = [1, x];
  while (!n.includes(p)) [k, p] = [k + 1, g.t[p][x]];
  const l = order(g, p);
  const good = coset.filter((y) => order(g, y) === k);
  const pow = g.sum ? `${k} · ${g.names[x]}` : k === 1 ? g.names[x] : /^\(|²|³|⁴|⁵|⁻|s.*r/.test(g.names[x]) ? `the power ${k} of ${g.names[x]}` : `${g.names[x]}${sup(k)}`;
  return (
    <Raised>
      <Choose names={given.map((q) => q.name)} at={which} on={(i) => mine.set({ which: i, x: given[i].x })} label={show === "centre" ? "Which group" : "A normal subgroup N and its group"} />
      <div className="duo">
        <Pieces
          all={cosets}
          label={show === "centre" ? "The cosets of the centre" : "The cosets of N"}
          under={show === "centre" ? "Each frame is a coset of the centre, which is the first one. Touch an element to take it for g." : "Each frame is a coset, and N is the first one. Below each element stands its order. Touch an element to take it for g."}
          off={(c) => (show === "centre" ? !span.includes(c[0]) : !c.includes(x))}
        >
          {(y) => <El key={y} g={g} x={y} look={show === "centre" ? (n.includes(y) ? "on" : span.includes(y) ? "soft" : undefined) : coset.includes(y) ? (good.includes(y) ? "on" : "warm") : undefined} ring={y === x} pressed={y === x} under={show === "orders" ? order(g, y) : undefined} on={() => mine.set({ x: y })} />}
        </Pieces>
        <div className="duo__say" aria-live="polite" style={{ "--say": show === "centre" ? "13em" : "13.5em" } as CSSProperties}>
          {show === "centre" ? (
            <>
              <p className="big">
                {k === 1 ? `${g.names[x]} lies in the centre.` : `With the centre, ${g.names[x]} fills ${span.length / n.length} of ${cosets.length} cosets.`}
              </p>
              <p>{k === 1 ? "It adds nothing to it." : `They are the cosets of its powers. All their elements ${list(g, span, 7)} commute with each other.`}</p>
              <p>No single g can fill all of them, since this group is not abelian.</p>
            </>
          ) : (
            <>
              <p className="big">
                {g.names[x]} has order {order(g, x)} = {k} · {l}.
              </p>
              <p>{k === 1 ? "It lies in N, so its coset has order 1." : `Its coset has order ${k}, because ${pow}${pow === g.names[p] ? "" : `, which is ${g.names[p]},`} is the first ${g.sum ? "multiple" : "power"} in N. And this has order ${l}.`}</p>
              <p>
                {good.length
                  ? `In this coset ${and(good.map((y) => g.names[y]))} ${good.length === 1 ? "has" : "have"} order ${k} ${good.length === 1 ? "itself" : "themselves"}.`
                  : `No member of this coset has order ${k} itself.`}{" "}
                {k === 1 ? "" : gcd(k, n.length) === 1 ? `N has ${n.length} elements, and ${k} and ${n.length} have no common divisor except 1.` : `N has ${count(n.length, "element")}, and ${k} and ${n.length} have the common divisor ${gcd(k, n.length)}.`}
              </p>
            </>
          )}
        </div>
      </div>
    </Raised>
  );
}
