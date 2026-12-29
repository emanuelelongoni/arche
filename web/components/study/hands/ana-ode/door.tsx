"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { Board, n1 } from "../ana-plane/parts";
import { num, type Pair } from "../ana-plane/two";
import { doorAt, shutAfter, slowest } from "./laws";

const START: { name: string; of: Pair }[] = [
  { name: "opened and let go", of: [1, 0] },
  { name: "shut, and pushed open", of: [0, 1] },
];
const [X, Y] = [(t: number) => n1(30 + t * 29), (y: number) => n1(130 - y * 105)];
const [U, V] = [(c: number) => n1(30 + c * 104), (r: number) => n1(180 - r * 150)];

/** The door with a brake of the reader's own, and below it how fast its slowest solution dies out. */
export default function Door() {
  const [{ c, s }, set] = useState({ c: 0.3, s: 0 });
  const [top, low] = [useRef<SVGSVGElement>(null), useRef<SVGSVGElement>(null)];
  const start = START[s].of;
  const curve = (k: number) => `M${Array.from({ length: 281 }, (_, i) => `${X(i / 20)} ${Y(doorAt(k, start, i / 20))}`).join("L")}`;
    // Rounded up, so that the sentence below is true.
  const [shut, best] = [c, 1].map((k) => Math.ceil(shutAfter(k, start, 0.01) * 10) / 10);
  const r = slowest(c);
  const go = (v: number) => set((o) => ({ ...o, c: clamp(Math.round(v * 20) / 20, 0.05, 4) }));
  return (
    <>
      <p>Pull the point: how much shall the oil brake? The grey curve is the door with c = 1.</p>
      <Choose names={START.map((o) => o.name)} at={s} on={(i) => set((o) => ({ ...o, s: i }))} label="The beginning" />
      <div className="duo duo--even">
        <Board box={top} h={240} label={`The angle of the door for c = ${num(c)}`}>
          <path className="pl-axes" d={`M0 ${Y(0)}H460`} />
          <path className="pl-line" d={curve(1)} />
          <path className="pl-line pl-line--a" d={curve(c)} />
          <text x={440} y={Y(0) + 20}>t</text>
        </Board>
        <Board box={low} h={240} label="For each c the rate at which the slowest solution dies out" over={<Grip svg={low} x={U(c)} y={V(r)} now={c} min={0.05} max={4} says={`c = ${num(c)}`} kind="b" label="How much the oil brakes" move={(x) => go((x - 30) / 104)} nudge={(d) => go(c + d / 20)} />}>
          <path className="pl-axes" d={`M20 ${V(0)}H460M30 0V200`} />
          <path className="pl-line" d={`M${Array.from({ length: 81 }, (_, i) => `${U(i / 20)} ${V(slowest(i / 20))}`).join("L")}`} />
          {[1, 2, 3, 4].map((k) => (
            <text key={k} x={U(k)} y={204}>{k}</text>
          ))}
          <text x={230} y={230}>how much the oil brakes, c</text>
        </Board>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">
          {c < 1 ? `c = ${num(c)}: the door swings through, again and again.` : c === 1 ? "c = 1: the best door, and the lost solution." : `c = ${num(c)}: the door creeps.`}
        </p>
        <p>
                    {c < 1 ? "The swings get smaller like " : "The slowest solution dies out like "}{c === 1 && <>t </>}<i>e</i><sup>{c === 1 ? "−t" : c < 1 ? `−${num(c)}t` : "−rt"}</sup>{c > 1 && <>, where <i>r</i> is about {num(r, 3)}</>}. Your door stays within a hundredth of shut from t = {dec(shut, 1)} on
          {c === 1 ? "." : `, and the door with c = 1 from t = ${dec(best, 1)} on.`}{" "}
          {c < 1 && shut < best ? "So yours is quicker here! That is luck with this bound. Ask for a small enough distance, and c = 1 wins, for its rate is the largest." : c === 1 ? "On both sides of c = 1 the lower curve falls. At c = 1 it has a corner, for there the two roots meet." : ""}
        </p>
      </div>
    </>
  );
}
