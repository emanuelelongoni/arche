"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { Board, n1 } from "../ana-plane/parts";
import { num } from "../ana-plane/two";
import { tidy } from "./collisions";
import "./observers.css";

const GIVEN = [
  { name: "towards each other", v: [3, -3] },
  { name: "one at rest", v: [4, 0] },
  { name: "one catches up", v: [5, 2] },
];
const [X, back] = [(v: number) => n1(230 + v * 30), (x: number) => (x - 230) / 30];

/** The velocities of two equal balls on a line of numbers, and a boat between them that the reader steers. */
export default function Mirror() {
  const [{ v, b }, set] = useState({ v: GIVEN[1].v, b: 0 });
  const box = useRef<SVGSVGElement>(null);
  const seen = v.map((x) => x - b);
  const meet = v[0] > v[1];
  const right = seen[0] + seen[1] === 0;
  const put = (i: number, x: number) => set((s) => ({ ...s, v: s.v.map((y, j) => (j === i ? tidy(x, 1, -6, 6) : y)) }));
  const steer = (x: number) => set((s) => ({ ...s, b: tidy(x, 0.5, -6, 6) }));
  return (
    <>
      <p>Two equal balls. Their velocities are the two points above the line. Your boat is the point below it. Steer it until you see a mirror.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.v.join() === v.join())} on={(i) => set({ v: GIVEN[i].v, b: 0 })} label="Two balls to begin with" />
      <Board
        h={200}
        box={box}
        label={`The velocities ${num(v[0])} and ${num(v[1])} on a line of numbers, and the boat at ${num(b)}`}
        over={
          <>
            {v.map((x, i) => (
              <Grip key={i} svg={box} x={X(x)} y={i ? 74 : 34} now={x} min={-6} max={6} kind={i ? "b" : "a"} label={i ? "Velocity of the second ball" : "Velocity of the first ball"} move={(p) => put(i, back(p))} nudge={(d) => put(i, x + d)} />
            ))}
            <Grip svg={box} x={X(b)} y={152} now={b} min={-6} max={6} kind="a" label="Velocity of your boat" move={(p) => steer(back(p))} nudge={(d) => steer(b + d / 2)} />
          </>
        }
      >
        {v.map((x, i) => (
          <path key={i} className={`pl-line pl-line--${i ? "b" : "a"}`} d={`M${X(b)} ${i ? 74 : 34}H${X(x)}`} />
        ))}
        <path className="obs-level" d={`M${X(b)} 12V152`} />
        <path className="pl-axes" d="M20 108H440" />
        {[-6, -4, -2, 0, 2, 4, 6].map((x) => (
          <text key={x} x={X(x)} y={126}>
            {num(x)}
          </text>
        ))}
        <text x={X(b)} y={190}>your boat</text>
      </Board>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        <p>
          On the bank: {num(v[0])} and {num(v[1])}. From your boat, with the velocity {num(b)}:
        </p>
        <p className="big">
          {num(seen[0])} and {num(seen[1])}
          {!meet ? "." : right ? ": a mirror." : ": no mirror."}
        </p>
        <p>
          {!meet
            ? "The first ball is not faster than the second, so it never reaches it. Pull its point to the right."
            : right
              ? `Both turn back: ${num(-seen[0])} and ${num(-seen[1])}. Add the velocity of the boat, and on the bank it is ${num(v[1])} and ${num(v[0])}. They have exchanged their velocities.`
              : "The two sides are not alike from here, so from here you cannot say what happens next. The two lines must be equally long, one on each side of the boat."}
        </p>
      </div>
    </>
  );
}
