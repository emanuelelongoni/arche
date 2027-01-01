"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { Board } from "../ana-plane/parts";
import { num } from "../ana-plane/two";
import { CORNERS } from "./sums";
import "./linearise.css";

const N = 5;
const [X, Y] = [(i: number) => 100 + i * 76, (j: number) => 60 + j * 62];
const upTo = [...Array(N).keys()];
const small = (i: number) => (i === 0 ? "1" : (10 ** -i).toFixed(i));

/** The quotient of the four corners by hk, for steps that the reader makes smaller in the order they like. */
export default function Order() {
  const [{ f, way }, set] = useState({ f: 0, way: [[0, 0]] as [number, number][] });
  const box = useRef<SVGSVGElement>(null);
  const [i, j] = way.at(-1)!;
  const go = (a: number, b: number) => {
    const next: [number, number] = [clamp(Math.round(a), 0, N - 1), clamp(Math.round(b), 0, N - 1)];
    if (next[0] !== i || next[1] !== j) set((s) => ({ ...s, way: next[0] + next[1] === 0 ? [[0, 0]] : [...s.way, next].slice(-30) }));
  };
  const value = (a: number, b: number) => CORNERS[f].of(10 ** -a, 10 ** -b);
  const say = (v: number) => (Math.abs(v) > 0.99 && Math.abs(v) < 0.99995 ? num(v, 4) : num(v));
  return (
    <>
      <p>Pull the point to the right, and h becomes ten times smaller each time. Pull it down, and k does. The numbers are Δ divided by hk.</p>
      <Choose names={CORNERS.map((c) => c.name)} at={f} on={(k) => set((s) => ({ ...s, f: k }))} label="The function" />
      <div className="duo">
        <Board h={350} box={box} label="A table of the quotients: h becomes smaller to the right, k becomes smaller downwards" over={<Grip svg={box} x={X(i)} y={Y(j)} now={i} min={0} max={N - 1} says={`h = ${small(i)}, k = ${small(j)}`} kind="b" label="How small h and k are" move={(x, y) => go((x - 100) / 76, (y - 60) / 62)} nudge={(d, up) => (up ? go(i, j - d) : go(i + d, j))} />}>
          {upTo.map((a) => (
            <g key={a}>
              <text x={X(a)} y={20}>
                {a === 0 ? "h = 1" : small(a)}
              </text>
              <text x={34} y={Y(a) + 6}>
                {a === 0 ? "k = 1" : small(a)}
              </text>
            </g>
          ))}
          <path className="pl-line pl-line--b" d={`M${way.map(([a, b]) => `${X(a)} ${Y(b)}`).join("L")}`} />
          {upTo.flatMap((b) =>
            upTo.map((a) => (
              <text key={`${a} ${b}`} x={X(a)} y={Y(b) + 28} className="num--goal">
                {say(value(a, b))}
              </text>
            )),
          )}
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            h = {small(i)} and k = {small(j)} give {say(value(i, j))}.
          </p>
          <p>
            {f === 1
              ? "Here the way does not matter. Every way on which h becomes small leads to 1, and only h counts. The derivative of this function is differentiable, and both mixed slopes at the corner are 1."
              : i === j
                ? "With h and k equal it is 0 all the way. Now let one of them run ahead."
                : i > j
                  ? "h is ahead. If k waits while h goes on, you come to −1. Whoever then lets k follow, and always stops with h far ahead, stays near −1."
                  : "k is ahead. If h waits while k goes on, you come to 1. Whoever then lets h follow, and always stops with k far ahead, stays near 1."}
          </p>
          <p className="hands__acts">
            <button type="button" className="drill__link" onClick={() => set((s) => ({ ...s, way: [[0, 0]] }))}>
              Begin again
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
