"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import "../ring-quotient/cells.css";

const GIVEN = [
  { x: 27, y: 48 },
  { x: 31, y: 25 },
  { x: 60, y: 70 },
  { x: 9, y: 91 },
];
const two = (k: number) => String(k).padStart(2, "0");

/** Two positions of the reader's own, added on the lock and on the counter. */
export default function Machines() {
  const [{ x, y }, set] = useState(GIVEN[0]);
  const counter = (x + y) % 100;
  const lock = ((Math.floor(x / 10) + Math.floor(y / 10)) % 10) * 10 + ((x + y) % 10);
  const carry = (x % 10) + (y % 10) >= 10;
  const row = (name: string, v: number) => (
    <>
      <span className="places__name">{name}</span>
      <span data-on={carry ? "full" : "part"}>{Math.floor(v / 10)}</span>
      <span data-on="part">{v % 10}</span>
    </>
  );
  return (
    <>
      <p>
        I add <Scrub value={x} min={0} max={99} label="The first position" show={two} on={(v) => set({ x: v, y })} /> and <Scrub value={y} min={0} max={99} label="The second position" show={two} on={(v) => set({ x, y: v })} /> on both machines.
      </p>
      <Choose names={GIVEN.map((g) => `${two(g.x)} + ${two(g.y)}`)} at={GIVEN.findIndex((g) => g.x === x && g.y === y)} on={(i) => set(GIVEN[i])} label="Two positions to begin with" />
      <div className="places" style={{ "--n": 3, "--few": 3 } as React.CSSProperties}>
        {row("the lock", lock)}
        {row("the counter", counter)}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">{carry ? "The counter carries." : "Here the machines agree."}</p>
        <p>
          {carry
            ? `On the right ${x % 10} + ${y % 10} = ${(x % 10) + (y % 10)} is too large for one digit. The counter hands a 1 to the left, and the lock forgets it. So the counter is ahead by 10, where 00 comes after 99.`
            : `On the right ${x % 10} + ${y % 10} = ${(x % 10) + (y % 10)} is one digit, so nothing is handed to the left.`}
        </p>
        <p>{x % 10 === 0 && y % 10 === 0 ? "Both positions have the right digit 0. In this part the machines never differ." : "With the left digit covered one never sees a difference."}</p>
      </div>
    </>
  );
}
