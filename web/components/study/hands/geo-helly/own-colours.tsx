"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { H, W, view } from "./field";
import { nearest, type P } from "./small";
import "./helly.css";

type Three = [P, P, P];
const SETS: { name: string; dash?: string; p: Three }[] = [
  { name: "full", p: [[1, 3.4], [-3.2, 0.5], [1.5, -2.7]] },
  { name: "dashed", dash: "9 6", p: [[1.2, -2], [-2.8, -2.2], [0.8, 2.6]] },
  { name: "dotted", dash: "2 6", p: [[3.6, 0], [-2.2, 1.5], [-1, -3]] },
];
const v = view(52);

/** Three triangles around 0. The reader chooses one corner of each, and exchanges the one that is not needed. */
export default function OwnColours() {
  const [at, set] = useState([0, 0, 0]);
  const t = at.map((k, i) => SETS[i].p[k]) as Three;
  const { z, by } = nearest(t);
  const free = [0, 1, 2].filter((i) => !by.includes(i));
  const inside = by.length === 3;
  const change = (i: number, k: number) => set(at.map((x, j) => (j === i ? k : x)));
  /** A free colour has a corner y with y·z ≤ 0. */
  const better = () => {
    const i = free[0];
    const dot = SETS[i].p.map((q) => q[0] * z[0] + q[1] * z[1]);
    change(i, dot.indexOf(Math.min(...dot)));
  };
  return (
    <>
      <p>Three triangles contain the hollow point 0. Choose one corner of each, so that the shaded triangle contains 0, too.</p>
      <div className="duo duo--even">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label={inside ? "The chosen triangle contains 0" : `The chosen triangle misses 0 by ${dec(Math.hypot(...z))}`}>
          <svg x={0} y={0} width={W} height={H} viewBox={`0 0 ${W} ${H}`}>
            <path className="body" d={v.d(t)} />
            {SETS.map((s) => (
              <path key={s.name} className="rim" strokeDasharray={s.dash} d={v.d(s.p)} />
            ))}
            {SETS.map((s, i) => s.p.map((q, k) => <text key={`${i}${k}`} className="mark" x={v.x(q) + (q[0] < 0 ? -20 : 10)} y={v.y(q) + (q[1] < 0 ? 20 : -8)}>{k + 1}</text>))}
            {!inside && <path className="rim rim--warm" d={v.line(z, z[0] ** 2 + z[1] ** 2)} />}
            {t.map((q, i) => (
              <circle key={i} className="crumb" cx={v.x(q)} cy={v.y(q)} r={7} />
            ))}
            {!inside && <circle className="dot-b" cx={v.x(z)} cy={v.y(z)} r={5} />}
            <circle className="spot" cx={v.x([0, 0])} cy={v.y([0, 0])} r={6} />
          </svg>
        </svg>
        <div className="duo__say" style={{ "--say": "20em" } as CSSProperties}>
          {SETS.map((s, i) => (
            <div key={s.name}>
              <p>The {s.name} triangle</p>
              <Choose names={["1", "2", "3"]} at={at[i]} on={(k) => change(i, k)} label={`Corner of the ${s.name} triangle`} />
            </div>
          ))}
          <div aria-live="polite">
            <p className="big">{inside ? "0 is inside." : `It misses 0 by ${dec(Math.hypot(...z))}.`}</p>
            <p>{inside ? "One corner of each, and 0 is an average of the three." : `For the amber point the ${free.map((i) => SETS[i].name).join(" and the ")} corner${free.length > 1 ? "s are" : " is"} not needed.`}</p>
          </div>
          {!inside && (
            <button type="button" className="drill__link" onClick={better}>
              Exchange the {SETS[free[0]].name} corner for one on the other side of the wall
            </button>
          )}
        </div>
      </div>
    </>
  );
}
