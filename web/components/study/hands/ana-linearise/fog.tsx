"use client";

import "./linearise.css";
import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { Board, n1 } from "../ana-plane/parts";
import { num, type Pair } from "../ana-plane/two";
import { GROUNDS, amiss, farNorth } from "./sums";

const [N, C, S] = [21, 200, 180];
const CELLS = Array.from({ length: N * N }, (_, i): Pair => [(i % N) - (N - 1) / 2, (N - 1) / 2 - Math.floor(i / N)]);
const near = (v: number) => (Math.abs(v) >= 1000 ? Math.round(v).toString().replace("-", "−") : num(v, Math.abs(v) < 0.0995 ? 5 : 2));
const WHY = [
  "The nearer you come, the worse it gets: ten times closer, and the error counts ten times as much. There is no derivative here.",
  "Come as close as you like, the picture stays the same. The error never becomes small in comparison with the step. There is no derivative here.",
  "Ten times closer, and the picture fades. That is what a derivative asks for.",
  "The picture fades here too: there is a derivative. Yet the slope to the east has no limit at the tent, so the test would have decided nothing.",
];

/** Four grounds round the tent. The colour of a place is the error of the two walks there, in comparison with the way to it. */
export default function Fog() {
  const [{ g, at, zoom }, set] = useState({ g: 0, at: [0.6, 0.4] as Pair, zoom: 0 });
  const box = useRef<SVGSVGElement>(null);
  const ground = GROUNDS[g];
  const unit = 10 ** -zoom;
  const step: Pair = [at[0] * unit, at[1] * unit];
  const [p, q] = ground.slopes;
  const wrong = amiss(ground, step);
  const go = (x: number, y: number) => set((s) => ({ ...s, at: [clamp(Math.round(x * 20) / 20, -1, 1), clamp(Math.round(y * 20) / 20, -1, 1)] }));
  const w = (S * 2) / N;
  const [x, y] = [C + at[0] * S, C - at[1] * S];
  return (
    <>
      <p>Choose a ground, and pull the point to where you want to go from the tent.</p>
      <Choose names={GROUNDS.map((o) => o.name)} at={g} on={(i) => set((s) => ({ ...s, g: i }))} label="The ground" />
      <div className="duo">
        <Board w={400} box={box} label="The ground round the tent from above, coloured by the error of the two walks" over={<Grip svg={box} x={x} y={y} now={at[0]} min={-1} max={1} says={`${dec(at[0])} to the east and ${dec(at[1])} to the north, times ${unit}`} kind="b" label="Where you want to go" move={(a, b) => go((a - C) / S, (C - b) / S)} nudge={(d, up) => (up ? go(at[0], at[1] + d / 20) : go(at[0] + d / 20, at[1]))} />}>
          {CELLS.map(([i, j]) => {
            const e = amiss(ground, [(i * 2 * unit) / N, (j * 2 * unit) / N]);
            const deep = Math.round(Math.min(1, Math.abs(e)) * 20) / 20;
            return deep > 0 && <rect key={`${i} ${j}`} x={n1(C + i * w - w / 2)} y={n1(C - j * w - w / 2)} width={n1(w)} height={n1(w)} className={e > 0 ? "fog-up" : "fog-down"} opacity={deep} />;
          })}
          <path className="goal" d={`M${C} ${C}H${x}V${y}`} />
          <circle cx={C} cy={C} r={5} className="pl-speck" />
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p className="lab">The picture is {zoom ? near(2 * unit) : 2} wide, and the tent stands in the middle.</p>
          {at[0] === 0 && at[1] === 0 ? (
            <p className="big">You are at the tent. Pull the point away.</p>
          ) : (
            <>
              <p className="big">
                The two walks promise the height {near(step[0] * p + step[1] * q)}. The ground is at {near(ground.height(...step))}.
              </p>
              <p>
                That is an error of {near(Math.abs(wrong))} times the way.{" "}
                {at[0] !== 0 && at[1] !== 0 && `At the tent the slope to the north was ${near(q)}. On your second edge it is as much as ${near(farNorth(ground, step))}.`}
              </p>
            </>
          )}
          <p>{WHY[g]}</p>
          <p className="hands__acts">
            <button type="button" className="drill__link" disabled={zoom === 4} onClick={() => set((s) => ({ ...s, zoom: s.zoom + 1 }))}>
              Ten times closer
            </button>
            <button type="button" className="drill__link" disabled={zoom === 0} onClick={() => set((s) => ({ ...s, zoom: s.zoom - 1 }))}>
              Back
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
