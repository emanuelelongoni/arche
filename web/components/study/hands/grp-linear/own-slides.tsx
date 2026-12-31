"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { signed } from "../kit";
import { cross, type Vec } from "./small";
import "./linear.css";

const GOALS: { name: string; u: Vec; v: Vec }[] = [
  { name: "a quarter turn", u: [0, 1], v: [-1, 0] },
  { name: "the exchange", u: [0, 1], v: [1, 0] },
  { name: "a half turn", u: [-1, 0], v: [0, -1] },
  { name: "a long arrow", u: [3, 2], v: [1, 1] },
];
const S = 38; // the fourth corner of the parallelogram reaches 5
const R = 3;
const [W, H] = [460, 420];
const at = ([x, y]: Vec) => `${W / 2 + x * S} ${H / 2 - y * S}`;
const say = ([x, y]: Vec) => `(${signed(x)}, ${signed(y)})`;
const small = (v: Vec) => Math.abs(v[0]) <= R && Math.abs(v[1]) <= R;
const add = (v: Vec, w: Vec, c: number): Vec => [v[0] + c * w[0], v[1] + c * w[1]];

function Arrow({ v, kind }: { v: Vec; kind: "a" | "b" }) {
  const l = Math.hypot(...v);
  const [x, y] = [v[0] / l, v[1] / l];
  const tip = (s: number): Vec => [v[0] - 0.32 * x - s * 0.16 * y, v[1] - 0.32 * y + s * 0.16 * x];
  return <path className={`hop hop-${kind}`} strokeWidth={2.6} d={`M${at([0, 0])}L${at(v)}M${at(tip(1))}L${at(v)}L${at(tip(-1))}`} />;
}

/** Two arrows that the reader changes by adding one to the other, on the way to a goal. */
export default function OwnSlides() {
  const [goal, aim] = useState(0);
  const [way, go] = useState<[Vec, Vec][]>([[[1, 0], [0, 1]]]);
  const [u, v] = way[way.length - 1];
  const g = GOALS[goal];
  const there = String([u, v]) === String([g.u, g.v]);
  const never = cross(g.u, g.v) !== 1;
  const moves: [string, Vec, Vec][] = [
    ["u + v for u", add(u, v, 1), v],
    ["v + u for v", u, add(v, u, 1)],
    ["u − v for u", add(u, v, -1), v],
    ["v − u for v", u, add(v, u, -1)],
  ];
  const n = way.length - 1;
  return (
    <>
      <p>Add one arrow to the other, or subtract it. Try to reach the dashed arrows. The first arrow, u, is the solid green one, and v is the amber one.</p>
      <Choose names={GOALS.map((x) => x.name)} at={goal} on={aim} label="The goal" />
      <div className="duo duo--even">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label={`u is ${say(u)} and v is ${say(v)}`}>
          {Array.from({ length: 2 * R + 1 }, (_, i) => i - R).map((i) => (
            <path key={i} className="thin" d={`M${at([i, -R])}L${at([i, R])}M${at([-R, i])}L${at([R, i])}`} opacity={i ? 0.5 : 1} />
          ))}
          <path className="slab" opacity={0.8} d={`M${at([0, 0])}L${at(u)}L${at(add(u, v, 1))}L${at(v)}Z`} />
          <path className="goal" strokeDasharray="6 6" d={`M${at([0, 0])}L${at(g.u)}`} />
          <path className="goal" strokeDasharray="2 5" d={`M${at([0, 0])}L${at(g.v)}`} />
          <Arrow v={u} kind="a" />
          <Arrow v={v} kind="b" />
          <text className="sym" x={W / 2 + u[0] * S + 14} y={H / 2 - u[1] * S - 10}>
            u
          </text>
          <text className="sym" x={W / 2 + v[0] * S + 14} y={H / 2 - v[1] * S - 10}>
            v
          </text>
        </svg>
        <div>
          <div className="slidemoves" role="group" aria-label="Moves">
            {moves.map(([t, p, q]) => (
              <button key={t} type="button" disabled={!small(p) || !small(q)} onClick={() => go([...way, [p, q]])}>
                {t}
              </button>
            ))}
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as CSSProperties}>
            <p className="big">{there ? `There, in ${n} moves.` : `u = ${say(u)}, v = ${say(v)}`}</p>
            <p>
              {n ? `After ${n} move${n === 1 ? "" : "s"} the` : "The"} area with its sign is {n ? "still " : ""}{say(u).slice(1, -1).split(", ")[0]} · {v[1] < 0 ? `(${signed(v[1])})` : v[1]} − {u[1] < 0 ? `(${signed(u[1])})` : u[1]} · {v[0] < 0 ? `(${signed(v[0])})` : v[0]} = 1.
            </p>
            {never && <p>The dashed arrows span the area −1. No chain of moves leads there.</p>}
          </div>
          <p className="hands__acts">
            <button type="button" className="drill__link" disabled={!n} onClick={() => go(way.slice(0, -1))}>
              One move back
            </button>
            <button type="button" className="drill__link" disabled={!n} onClick={() => go(way.slice(0, 1))}>
              From the beginning
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
