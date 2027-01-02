"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { Board, n1 } from "../ana-plane/parts";
import { num } from "../ana-plane/two";
import { LISTS } from "./lengths";
import "./operators.css";

const SEEN = 26;
const [X, Y] = [(n: number) => 34 + (n - 0.5) * 22.4, (v: number) => 180 - v * 58];

/** An endless list, of which the reader replaces the first N entries by 0. What is left of its length? */
export default function Tail() {
  const [{ at, N }, set] = useState({ at: 0, N: 0 });
  const box = useRef<SVGSVGElement>(null);
  const list = LISTS[at];
  const s = list.after(N);
  const go = (n: number) => set((o) => ({ ...o, N: clamp(Math.round(n), 0, SEEN) }));
  return (
    <>
      <p>Subtract a finite list: pull the bar, and all entries to the left of it become 0. That costs nothing.</p>
      <Choose names={LISTS.map((l) => l.name)} at={at} on={(i) => set((o) => ({ ...o, at: i }))} label="The list" />
      <Board w={640} h={360} box={box} label={`The list after ${N} entries: the largest size is ${dec(s, 3)}`} over={<Grip svg={box} x={n1(X(N + 0.5))} y={330} now={N} min={0} max={SEEN} says={`the first ${N} entries`} kind="b" label="How many entries are replaced" move={(x) => go((x - 34) / 22.4)} nudge={(d) => go(N + d)} />}>
        <rect x={n1(X(N + 0.5))} y={n1(Y(s))} width={640} height={n1(116 * s)} className="tail-strip" />
        <path className="pl-axes" d="M0 180H640" />
        <path className="pl-line pl-line--b" d={`M${n1(X(N + 0.5))} 14V330`} />
        {Array.from({ length: SEEN }, (_, i) => i + 1).map((n) => (
          <circle key={n} cx={n1(X(n))} cy={n1(Y(n <= N ? 0 : list.at(n)))} r={n <= N ? 3 : 5} className={n <= N ? "pl-speck" : "dot-a"} />
        ))}
      </Board>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.5em" } as React.CSSProperties}>
        <p className="big">
          {N ? `After ${N === 1 ? "the first entry" : `the first ${N} entries`} the sizes reach up to ${num(s, 3)}.` : `The whole list has the length ${num(s, 3)}.`}
        </p>
        <p>{Math.abs(s - list.left) < 1e-9 ? `Whoever takes away more gains nothing: the length of the class is ${num(list.left)}. ${list.says}` : N === 0 ? "Pull the bar to the right." : N < 9 ? "Take away more." : list.says}</p>
      </div>
    </>
  );
}
