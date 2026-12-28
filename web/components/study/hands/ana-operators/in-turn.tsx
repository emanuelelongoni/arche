"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { Axes, Board, plane } from "../ana-plane/parts";
import { add, apply, exp, size, times, type Four, type Pair } from "../ana-plane/two";
import { together, turns } from "./lengths";

const LAWS: { name: string; A: Four; B: Four; meet: boolean }[] = [
  { name: "the two matrices of the text", A: [0, 1, 0, 0], B: [0, 0, 1, 0], meet: false },
  { name: "a turn and a stretch", A: [0, -1.5, 1.5, 0], B: [0.6, 0, 0, -0.6], meet: false },
  { name: "a turn and a growth", A: [0, -1.5, 1.5, 0], B: [0.5, 0, 0, 0.5], meet: true },
];

/** Two laws followed in turn, in n turns, and both at once. */
export default function InTurn() {
  const [{ at, n, from }, set] = useState({ at: 0, n: 1, from: [1, 0.5] as Pair });
  const box = useRef<SVGSVGElement>(null);
  const { A, B, meet } = LAWS[at];
  const parts = turns(A, B, n, from, n > 8 ? 2 : 12);
  const both = Array.from({ length: 61 }, (_, i) => apply(exp(times(i / 60, add(A, B))), from));
  const [end, goal] = [parts.at(-1)!.at(-1)!, apply(together(A, B), from)];
  const gap = Math.hypot(end[0] - goal[0], end[1] - goal[1]);
  const p = plane(230, 200, 175 / Math.max(1.5, ...[...parts.flat(), ...both].map(size)));
  const [x, y] = p.at(from);
  const go = (u: number, v: number) => set((s) => ({ ...s, from: [clamp(Math.round(u * 4) / 4, -1, 1.5), clamp(Math.round(v * 4) / 4, -0.75, 1.5)] }));
  return (
    <>
      <p>One unit of time, divided into n turns. In each turn you follow first B and then A, each for the n-th part of the time.</p>
      <Choose names={LAWS.map((l) => l.name)} at={at} on={(i) => set((s) => ({ ...s, at: i }))} label="The two laws" />
      <div className="duo">
        <Board box={box} label={`The way in turns ends ${dec(gap, 3)} away from the way of both laws at once`} over={<Grip svg={box} x={x} y={y} now={from[0]} min={-1} max={1.5} says={`(${dec(from[0])}, ${dec(from[1])})`} kind="a" label="Where you begin" move={(u, v) => go(...p.back(u, v))} nudge={(d, up) => (up ? go(from[0], from[1] + d / 4) : go(from[0] + d / 4, from[1]))} />}>
          <Axes p={p} />
          <path className="pl-line pl-line--a" d={p.path(both)} />
          {parts.map((q, i) => (
            <path key={i} className={i % 2 ? "pl-line pl-line--b" : "pl-line pl-line--b pl-line--dash"} d={p.path(q)} />
          ))}
          <circle cx={p.at(goal)[0]} cy={p.at(goal)[1]} r={6} className="dot-a" />
          <circle cx={p.at(end)[0]} cy={p.at(end)[1]} r={6} className="found" />
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p>
            <i>n</i> = <Scrub value={n} min={1} max={40} label="The number of turns" on={(v) => set((s) => ({ ...s, n: v }))} />
          </p>
          <p className="big">{gap < 5e-7 ? "You arrive where both at once lead you." : `You arrive ${dec(gap, 3)} away from where both at once lead you.`}</p>
          <p>
            {size0(from)
              ? "You begin at 0, and neither law moves you."
              : meet
                ? "These two commute. It does not matter how often you change, and once is enough."
                : n === 1
                  ? "The broken line is B, the full one is A, and the green one is both at once. Now change more often."
                  : gap < 5e-7
                    ? "From this place it happens to fit. Begin somewhere else."
                    : "Take twice as many turns, and look at the distance again."}
          </p>
        </div>
      </div>
    </>
  );
}
const size0 = ([x, y]: Pair) => x === 0 && y === 0;
