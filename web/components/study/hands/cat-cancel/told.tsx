"use client";

import { useState } from "react";
import { Choose, signed } from "../kit";
import { F, decided, parts, rank, type Point } from "./fractions";
import "./told.css";

const GRID: Point[] = [2, 1, 0, -1, -2].flatMap((j) => [-2, -1, 0, 1, 2].map((i): Point => [i, j]));
const same = (p: Point, q: Point) => p[0] === q[0] && p[1] === q[1];
const GIVEN: { name: string; told: Point[] }[] = [
  { name: "2 and 3", told: [[1, 0], [0, 1]] },
  { name: "only 4", told: [[2, 0]] },
  { name: "6 and 2/3", told: [[1, 1], [1, -1]] },
  { name: "nothing", told: [] },
];
const name = (p: Point) => {
  const [n, d] = parts(p);
  return d === 1 ? `${n}` : `${n}/${d}`;
};

/** The reader chooses at which fractions the values of F are told, and sees at which others they follow. */
export default function Told() {
  const [told, set] = useState<Point[]>(GIVEN[1].told);
  const follow = GRID.filter((p) => decided(told, p) && !told.some((q) => same(p, q)));
  const r = rank(told);
  const open = GRID.length - follow.length - told.length;
  return (
    <>
      <p>Fractions made of twos and threes: a step to the right doubles, a step up multiplies by 3. Press the ones whose value I shall tell you. I tell as few as you like.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.told.length === told.length && g.told.every((p) => told.some((q) => same(p, q))))} on={(i) => set(GIVEN[i].told)} label="Tell the values at" />
      <div className="duo">
        <div className="fractions">
          {GRID.map((p) => {
            const is = told.some((q) => same(p, q)) ? "told" : decided(told, p) ? "follows" : undefined;
            return (
              <button key={p.join()} type="button" data-is={is} aria-label={`${name(p)}: ${is ? `${is === "told" ? "told" : "it follows that the value is"} ${F(p)}` : "not known"}`} onClick={() => set(is === "told" ? told.filter((q) => !same(p, q)) : [...told, p])}>
                {name(p)}
                <b>{is ? signed(F(p)) : ""}</b>
              </button>
            );
          })}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">
            {told.length ? `${told.length} told, ${follow.length} follow.` : "Nothing told, and yet one follows."}
          </p>
          <p>
            {r === 2
              ? "Now all of them are decided. Two values are enough, if the two fractions do not lie on one line with 1."
              : r === 1
                ? "Only what lies on one line with 1 and the told ones is decided. About the others you know nothing yet."
                : "F(1) = F(1 · 1) = F(1) + F(1). So F(1) = 0, whatever F is."}
          </p>
          {told.some((p) => same(p, [2, 0])) && !told.some((p) => same(p, [1, 0])) && <p>From 4 one gets 2, since F(2) + F(2) = F(4) = 2.</p>}
          {open > 0 && r === 1 && <p>{open} are still open.</p>}
        </div>
      </div>
    </>
  );
}
