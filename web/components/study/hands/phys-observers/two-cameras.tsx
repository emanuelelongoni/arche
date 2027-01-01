"use client";

import { useRef, useState } from "react";
import { Choose, Scrub } from "../kit";
import { about } from "../ana-complex/steps";
import { Board, n1 } from "../ana-plane/parts";
import { num } from "../ana-plane/two";
import { MOTIONS } from "./falls";
import "./observers.css";

const FIRST = [2, 1, 1];

/** Two films of one motion, taken at different speeds, laid on each other. */
export default function TwoCameras() {
  const [{ i, k, n }, set] = useState({ i: 1, k: FIRST[1], n: 3 });
  const box = useRef<SVGSVGElement>(null);
  const { s, range } = MOTIONS[i];
  const film = (f: number) => (t: number) => s(f * t, k) / s(f, k);
  const [mine, other] = [film(1), film(n)];
  const top = Math.max(mine(3), other(3));
  const [X, Y] = [(t: number) => n1(40 + t * 130), (v: number) => n1(250 - (v / top) * 225)];
  const curve = (f: (t: number) => number) => `M${Array.from({ length: 61 }, (_, j) => `${X(j / 20)} ${Y(f(j / 20))}`).join("L")}`;
  return (
    <>
      <p>One motion, two films. The brown one runs faster. Both are laid on each other so that the first rounds agree.</p>
      <Choose names={MOTIONS.map((m) => m.name)} at={i} on={(j) => set((o) => ({ ...o, i: j, k: FIRST[j] }))} label="A motion" />
      <div className="duo">
        <Board h={290} box={box} label="The ways of the two films in terms of the way of the first round">
          <path className="pl-axes" d="M20 250H440M40 10V270" />
          <path className="obs-level" d={`M40 ${Y(1)}H${X(1)}V250`} />
          <path className="pl-line pl-line--a" d={curve(mine)} />
          <path className={`pl-line pl-line--b${i ? "" : " pl-line--dash"}`} d={curve(other)} />
          {[1, 2, 3].map((t) => (
            <text key={t} x={X(t)} y={270}>
              {t}
            </text>
          ))}
          <text x={370} y={286}>rounds</text>
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p>
            {i === 0 ? "The way is t to the power " : i === 1 ? "The way is t² + kt with k = " : "The paper has a time of its own, its final speed divided by g. Here it is "}
            <Scrub value={k} min={range[0]} max={range[1]} step={0.25} label={i === 0 ? "The exponent" : "The hidden time"} show={(v) => num(v)} on={(v) => set((o) => ({ ...o, k: v }))} />
            {i === 2 && (k === 1 ? " round" : " rounds")}. The other film runs <Scrub value={n} min={2} max={6} px={20} label="How many times as fast" on={(v) => set((o) => ({ ...o, n: v }))} /> times as fast.
          </p>
          <p>
            After two rounds the way is {about(mine(2))} times that of the first round. In the other film it is {about(other(2))} times.
          </p>
          <p className="big">{i === 0 ? "One curve. A stranger cannot tell the films apart." : "Two curves. A time hides in this motion."}</p>
          <p>
            {i === 0
              ? "Take any power and any speed. The curves never part."
              : i === 1
                ? `At the time ${num(k)} the push and the fall have brought it equally far. This moment is a mark in the film. Long after it the motion looks like t² alone, and long before it like a steady one.`
                : "Long before this time the fall is nearly free, and long after it nearly steady. In between one can see how old the fall is."}
          </p>
        </div>
      </div>
    </>
  );
}
