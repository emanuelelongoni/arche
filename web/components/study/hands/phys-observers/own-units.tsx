"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { digits, inUnits, swing, type Dimension } from "./units";
import "./observers.css";

const THINGS = [
  { name: "keys on a string", l: 1, m: 0.2, g: 9.8, what: "the keys" },
  { name: "a lamp in a church", l: 20, m: 40, g: 9.8, what: "the lamp" },
  { name: "keys on the Moon", l: 1, m: 0.2, g: 1.62, what: "the keys" },
];

/** A swing of the reader's choice, measured in units of the reader's choice. */
export default function OwnUnits() {
  const [{ i, l, at }, set] = useState({ i: 0, l: THINGS[0].l, at: [0, 0, 0] });
  const { m, g, what } = THINGS[i];
  const T = swing(l, g);
  const units: { of: string; names: string[]; long: number[] }[] = [
    { of: "The unit of length is", names: ["a metre", "a foot", "the thread itself"], long: [1, 0.3048, l] },
    { of: "The unit of time is", names: ["a second", "a minute", "the time that makes g = 1"], long: [1, 60, 0] },
    { of: "The unit of mass is", names: ["a kilogram", "a gram", `${what}`], long: [1, 0.001, m] },
  ];
  const [ul, um] = [units[0].long[at[0]], units[2].long[at[2]]];
  const ut = at[1] === 2 ? Math.sqrt(ul / g) : units[1].long[at[1]];
  const unit: Dimension = [ul, ut, um];
  const [L, M, H, S] = [inUnits(l, [1, 0, 0], unit), inUnits(m, [0, 0, 1], unit), inUnits(g, [1, -2, 0], unit), inUnits(T, [0, 1, 0], unit)];
  const one = at.every((x) => x === 2);
  const ann = 2 * Math.sqrt(L);
  const good = Math.abs(ann / S - 1) < 0.02;
  const say = digits;
  return (
    <>
      <p>Choose a swing, and then choose your units.</p>
      <Choose names={THINGS.map((x) => x.name)} at={THINGS.findIndex((x, k) => k === i && x.l === l)} on={(k) => set((s) => ({ ...s, i: k, l: THINGS[k].l }))} label="Something that swings" />
      {units.map((u, k) => (
        <div key={u.of}>
          <p>{u.of}</p>
          <Choose names={u.names} at={at[k]} on={(j) => set((s) => ({ ...s, at: s.at.map((x, q) => (q === k ? j : x)) }))} label={u.of} />
        </div>
      ))}
      <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
        <p>
          The thread is <Scrub value={l} min={0.5} max={30} step={0.5} px={8} label="Length of the thread in metres" show={(v) => String(v)} on={(v) => set((s) => ({ ...s, l: v }))} /> metres long. In your units <i>l</i> = {say(L)}, <i>m</i> = {say(M)}, <i>g</i> = {say(H)}.
        </p>
        <p className="big">One swing takes {say(S)} of your units of time.</p>
        <p>
          {one
            ? `Now l, m and g are all 1. Take another thread, or go to the Moon: it stays ${say(S)}. This number is C for small swings.`
            : `Ann's 2√l gives ${say(ann)}: ${good ? "about right, within two parts in a hundred, in metres and seconds and on the Earth." : "wrong here."} And 2π · √(l/g) gives ${say(swing(L, H))}, in these units as in all others.`}
        </p>
        <p>The time is calculated with the law for small swings: {dec(T)} seconds.</p>
      </div>
    </>
  );
}
