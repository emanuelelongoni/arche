"use client";

import { useRef } from "react";
import { Choose, Grip, kept } from "../kit";
import { Boxes, Count, count, listed } from "../grp-shared/board";
import { type Group, dihedral, elements, generated, leftCosets, order, perm, power, symmetric, upTo } from "../grp-shared/groups";

/** The nine cells of a square under quarter turns, numbered by rows. */
const TURN = upTo(9).map((i) => (i % 3) * 3 + 2 - Math.floor(i / 3));
const powersOf = (p: number[], n: number): [string, number[]][] => {
  const out: [string, number[]][] = [["e", upTo(p.length)]];
  for (let k = 1; k < n; k++) out.push([power("r", k), out[k - 1][1].map((x) => p[x])]);
  return out;
};
interface Acting {
  name: string;
  g: Group;
  at: [number, number][];
  lines: string;
  x: number;
  y: number;
}
export const ACTIONS: Acting[] = [
  { name: "S₃ on three numbers", g: symmetric(3, "S₃"), at: [[260, 60], [420, 250], [100, 250]], lines: "", x: 0, y: 1 },
  { name: "the symmetries of a square", g: dihedral(4, "D₄"), at: [[120, 60], [400, 60], [400, 260], [120, 260]], lines: "M120 60H400V260H120Z", x: 0, y: 1 },
  { name: "nine cells, quarter turns", g: generated("the quarter turns", 9, [], powersOf(TURN, 4)), at: upTo(9).map((i) => [140 + 120 * (i % 3), 50 + 110 * Math.floor(i / 3)]), lines: "M200 0V320M320 0V320M85 105H435M85 215H435", x: 0, y: 2 },
  { name: "two pairs", g: generated("the four", 4, [perm(4, [1, 2]), perm(4, [3, 4])]), at: [[120, 70], [400, 70], [120, 250], [400, 250]], lines: "M120 70H400M120 250H400", x: 0, y: 2 },
];
const own = kept({ a: 0, x: ACTIONS[0].x, y: ACTIONS[0].y });

/** The elements that carry one point to another. The reader takes the two points: `one` shows a single place, `all` the place of every coset. */
export default function Carry({ show = "one" }: { show?: "one" | "all" }) {
  const { a, x, y } = own.use();
  const { g, at, lines } = ACTIONS[a];
  const svg = useRef<SVGSVGElement>(null);
  const near = (px: number, py: number) => at.reduce((best, [qx, qy], i) => (Math.hypot(qx - px, qy - py) < Math.hypot(at[best][0] - px, at[best][1] - py) ? i : best), 0);
  const hit = elements(g).filter((k) => g.perms[k][x] === y);
  const stay = elements(g).filter((k) => g.perms[k][x] === x);
  const piles = leftCosets(g, stay);
  const place = piles.map((p) => g.perms[p[0]][x]);
  const names = (s: number[]) => listed(s.map((k) => g.names[k]));
  const inGreen = `${hit.length === 1 ? "That is" : "Those are"} all of h Gₓ, with h = ${g.names[hit[0]]}`;
  const grip = (who: "x" | "y", i: number, side: number) => (
    <>
      <text x={at[i][0] + side * 20} y={at[i][1] - 18} className="cap">
        {who}
      </text>
      <Grip svg={svg} x={at[i][0] + side * 15} y={at[i][1]} now={i + 1} kind={who === "x" ? "a" : "b"} label={who === "x" ? "The point x" : "The point y"} move={(px, py) => own.set({ [who]: near(px, py) })} nudge={(d) => own.set({ [who]: (i + d + at.length) % at.length })} />
    </>
  );
  return (
    <>
      <p>{show === "one" ? "Pull x and y to any two points." : "Your x once more. Now every element of the group has its pile, over the place to which it carries x."}</p>
      <Choose names={ACTIONS.map((z) => z.name)} at={a} on={(i) => own.set({ a: i, x: ACTIONS[i].x, y: ACTIONS[i].y })} label="Which group, on which points" />
      <div className="duo">
        <svg ref={svg} viewBox="40 0 440 325" className="art art--square" role="group" aria-label={`x is the point ${x + 1}, y is the point ${y + 1}`}>
          <path d={lines} className="axis" />
          {at.map(([px, py], i) => (
            <g key={i}>
              <circle cx={px} cy={py} r={27} fill={place.includes(i) ? "var(--canopy-tint)" : "var(--air-2)"} />
              <text x={px} y={py + 46}>{i + 1}</text>
            </g>
          ))}
          {grip("x", x, -1)}
          {grip("y", y, 1)}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": show === "one" ? "14em" : "17em" } as React.CSSProperties}>
          {show === "one" ? (
            <>
              <p className="big">
                {hit.length ? `${Count(hit.length, "element")} ${hit.length === 1 ? "carries" : "carry"} ${x + 1} to ${y + 1}.` : `Nothing carries ${x + 1} to ${y + 1}.`}
              </p>
              <p>{hit.length ? `${hit.length === 1 ? "It is" : "They are"} ${names(hit)}.` : "So there is no h to begin with, and no coset."}</p>
              <p>
                The point {x + 1} itself is left alone by {stay.length === 1 ? "e only" : names(stay)}. {hit.length ? (x === y ? "Here the two questions are the same." : `${inGreen}.`) : "But that does not help here."}
              </p>
              <p>{hit.length ? "" : "The places that x can reach are green."}</p>
            </>
          ) : (
            <>
              <Boxes g={g} sets={piles} label="The piles" head={(i) => `over ${place[i] + 1}`} tone={(i) => (place[i] === y ? "on" : undefined)} mark={(k) => (stay.includes(k) ? "on" : undefined)} />
              <p className="big" style={{ marginTop: 14 }}>
                {order(g)} = {piles.length} · {stay.length}
              </p>
              <p>
                {Count(piles.length, "place")}, and {count(stay.length, "element")} for each. {piles.length < at.length ? `The other ${at.length - piles.length} of the ${at.length} points have no pile, for x does not get there.` : "Every point has its pile."}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
