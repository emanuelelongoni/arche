"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Tap, count, list } from "./draw";
import { factorial, pieces, round, upTo } from "./perm";

const GIVEN = [
  { name: "a path", n: 5, l: [[0, 1], [1, 2], [2, 3], [3, 4]] },
  { name: "a star", n: 5, l: [[0, 1], [0, 2], [0, 3], [0, 4]] },
  { name: "a triangle and more", n: 5, l: [[0, 1], [1, 2], [0, 2], [3, 4]] },
  { name: "no lines", n: 5, l: [] as number[][] },
];
const key = (l: number[][]) => l.map((x) => x.join()).sort().join(" ");

/** The reader's list of allowed exchanges as a drawing, and how many seatings it reaches. */
export default function Lines() {
  const [{ n, l }, set] = useState(GIVEN[2]);
  const [held, hold] = useState<number | null>(null);
  const ps = pieces(n, l);
  const all = ps.reduce((t, p) => t * factorial(p.length), 1);
  const spare = l.length - (n - ps.length);
  const still = ps.filter((p) => p.length < 2).flat();
  const seat = (i: number) => {
    const t = (2 * Math.PI * i) / n - Math.PI / 2;
    return [round(200 + 112 * Math.cos(t)), round(146 + 112 * Math.sin(t))] as const;
  };
  const press = (x: number) => {
    if (held === null) return hold(x);
    if (held !== x) {
      const e = [Math.min(held, x), Math.max(held, x)];
      set({ n, l: l.some((y) => y.join() === e.join()) ? l.filter((y) => y.join() !== e.join()) : [...l, e] } as (typeof GIVEN)[0]);
    }
    hold(null);
  };
  return (
    <>
      <p>
        <Scrub value={n} min={2} max={7} px={26} label="How many chairs" on={(v) => { hold(null); set({ n: v, l: l.filter((e) => e[1] < v) } as (typeof GIVEN)[0]); }} /> chairs. Press two of them to draw a line, or to take it away: these two may exchange.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.n === n && key(g.l) === key(l))} on={(i) => { hold(null); set(GIVEN[i]); }} label="A drawing to begin with" />
      <div className="duo">
        <svg viewBox="0 0 400 292" className="art art--square rings" role="group" aria-label={`Lines: ${l.map(([a, b]) => `${a + 1} and ${b + 1}`).join(", ") || "none"}`}>
          {l.map(([a, b]) => (
            <path key={`${a} ${b}`} className="pway" d={`M${seat(a).join(" ")}L${seat(b).join(" ")}`} />
          ))}
          {upTo(n).map((i) => (
            <Tap key={i} x={seat(i)[0]} y={seat(i)[1]} label={`Chair ${i + 1}`} pressed={held === i} on={() => press(i)}>
              <circle r={20} className={`spot ${held === i ? "spot--other" : still.includes(i) ? "spot--stays" : ""}`} />
              <text y={7}>{i + 1}</text>
            </Tap>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{ps.length === 1 ? `Connected: all ${all} seatings are reached.` : `${ps.length} pieces: ${all} of ${factorial(n)} seatings.`}</p>
          {ps.length > 1 && (
            <p>
              {all === 1 ? "Nobody can move, and there is one seating." : `The pieces have ${list(ps.map((p) => p.length).sort((a, b) => b - a))} points, and ${ps.map((p) => p.length).sort((a, b) => b - a).map((k) => `${k}!`).join(" · ")} = ${all}. `}
              {all > 1 && still.length > 0 && `Whoever sits on ${list(still.map((x) => x + 1))} never moves.`}
            </p>
          )}
          <p>
            {count(l.length, "line")}, and {n} − 1 = {n - 1}.{" "}
            {spare ? `${spare === 1 ? "One line lies" : `${spare} lines lie`} inside a piece that would hold together without ${spare === 1 ? "it" : "them"}${ps.length > 1 && l.length >= n - 1 ? ". So the right number is not enough" : ""}.` : ps.length === 1 ? "No line can be spared: this is a tree." : `Each line has joined two pieces. ${count(ps.length - 1, "more line")} of this kind would be enough.`}
          </p>
        </div>
      </div>
    </>
  );
}
