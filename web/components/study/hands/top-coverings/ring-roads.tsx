"use client";

import { useState } from "react";
import { dec } from "../numbers";
import { reduce } from "./shuffles.ts";
import "./coverings.css";

const STEPS = [1, -1, 2, -2];
const NAME: Record<string, string> = { "1": "a", "-1": "a⁻¹", "2": "b", "-2": "b⁻¹" };
const MOST = 5;
const WAY: Record<string, [number, number]> = { "1": [1, 0], "-1": [-1, 0], "2": [0, -1], "-2": [0, 1] };
const LONG = [104, 52, 26, 13, 6.5];
/** Where the end of a reduced word lies on the map. */
const place = (w: number[]) => w.reduce<[number, number]>(([x, y], l, k) => [x + WAY[l][0] * LONG[k], y + WAY[l][1] * LONG[k]], [320, 215]);
const roads: { from: [number, number]; to: [number, number]; a: boolean }[] = [];
const grow = (w: number[]) => {
  if (w.length === MOST) return;
  for (const l of STEPS)
    if (w[w.length - 1] !== -l) {
      roads.push({ from: place(w), to: place([...w, l]), a: Math.abs(l) === 1 });
      grow([...w, l]);
    }
};
grow([]);

/** Two ring roads and their map, a tree. */
export default function RingRoads() {
  const [walk, setWalk] = useState<number[]>([]);
  const at = reduce(walk);
  const count = (l: number) => walk.filter((k) => k === l).length - walk.filter((k) => k === -l).length;
  const [p, q] = [count(1), count(2)];
  const counts = p === 0 && q === 0;
  const home = at.length === 0;
  return (
    <>
      <p>Walk on two ring roads that touch at the crossing. One round is a or b, forwards or backwards. The picture is a part of the map, up to five rounds from the beginning. Every word in which nothing can be cancelled has its own crossing. At the edge of the picture you can only go back.</p>
      <div className="choose" role="group" aria-label="Walk one round">
        {STEPS.map((l) => (
          <button key={l} type="button" disabled={at.length >= MOST && at[at.length - 1] !== -l} onClick={() => setWalk([...walk, l])}>
            {NAME[l]}
          </button>
        ))}
        <button type="button" onClick={() => setWalk([])}>
          begin again
        </button>
      </div>
      <svg viewBox="0 0 640 430" className="art cov" role="img" aria-label={`The map of two ring roads. You are ${at.length} rounds from the beginning.`}>
        {roads.map((r, k) => (
          <path key={k} className={r.a ? "a" : "b"} style={{ strokeWidth: 1.4, strokeDasharray: "none" }} d={`M${r.from.join(" ")}L${r.to.join(" ")}`} />
        ))}
        <path className="walk" d={`M${at.map((_, k) => place(at.slice(0, k)).join(" ")).concat([place(at).join(" ")]).join("L")}`} />
        <circle className="open" cx="320" cy="215" r="7" />
        <circle className="mine" cx={place(at)[0]} cy={place(at)[1]} r="7" />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.6em" } as React.CSSProperties}>
        <p className="big">
          {walk.length === 0 ? "You are at the beginning." : `Rounds on a: ${dec(p, 0)}, on b: ${dec(q, 0)}. The place is ${home ? "the beginning" : at.map((l) => NAME[l]).join(" ")}.`}
        </p>
        <p>{walk.length === 0 ? "Try a, b, a⁻¹, b⁻¹." : home ? "The whole walk can be pulled together." : counts ? "The counts say that you are back. The map says that you are not." : "On the full map different crossings can have the same counts."}</p>
      </div>
    </>
  );
}
