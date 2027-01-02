"use client";

import { useRef, useState } from "react";
import { Grip, Scrub, signed } from "../kit";
import { clamp } from "../numbers";
import { LEAVES, compare, inside, type Ball } from "./halving";
import { Part } from "./own-walk";
import "./near.css";

const [W, TOP, GAP] = [960, 30, 62];
const X = (i: number) => 50 + (i * (W - 100)) / 15;
/** Where the branch of the numbers sits that agree on their last `depth` binary digits: the leaves from i on. */
const middle = (i: number, depth: number) => {
  const wide = 16 / 2 ** depth;
  const first = Math.floor(i / wide) * wide;
  return X(first + (wide - 1) / 2);
};
const some = ({ p, depth }: Ball) => {
  const m = 2 ** depth;
  const r = p % m;
  return [r - m, r, r + m, r + 2 * m].map(signed).join(", ");
};

/** Two balls of the halving distance, each a branch of the tree. The reader moves the centres and changes the radii. */
export default function Balls() {
  const svg = useRef<SVGSVGElement>(null);
  const [balls, setBalls] = useState<[Ball, Ball]>([
    { p: 5, depth: 3 },
    { p: 3, depth: 2 },
  ]);
  const put = (i: 0 | 1, change: Partial<Ball>) => setBalls((b) => (i ? [b[0], { ...b[1], ...change }] : [{ ...b[0], ...change }, b[1]]));
  const [a, b] = balls;
  const how = compare(a, b);
  const kinds = ["a", "b"] as const;
  const edges = [1, 2, 3, 4].flatMap((depth) => Array.from({ length: 2 ** depth }, (_, j) => ({ depth, i: (j * 16) / 2 ** depth })));
  const ball = (i: 0 | 1) => (
    <>
      <span className={`ink-${kinds[i]}`}>
        <i>B</i>({balls[i].p}, </span>
      <Scrub value={-balls[i].depth} min={-4} max={0} px={26} label={`Radius of ball ${i + 1}`} show={(v) => (v === 0 ? 2 : <Part k={-v - 1} />)} on={(v) => put(i, { depth: -v })} />
      <span className={`ink-${kinds[i]}`}>)</span>
    </>
  );
  return (
    <>
      <p>
        Two balls: {ball(0)} and {ball(1)}. Pull a centre to another number, or change a radius. Can you make the two overlap only in part?
      </p>
      <svg ref={svg} viewBox={`0 0 ${W} 392`} className="art" role="group" aria-label="The numbers from 0 to 15 at the ends of a tree, and the branches of the two balls">
        {edges.map(({ depth, i }) => {
          const [x0, x1] = [middle(i, depth - 1), middle(i, depth)];
          const [y0, y1] = [TOP + (depth - 1) * GAP, TOP + depth * GAP];
          const d = `M${x0} ${y0}C${x0} ${y0 + 30} ${x1} ${y1 - 34} ${x1} ${y1}`;
          const on = balls.map((o) => depth > o.depth && inside(o, LEAVES[i]));
          return (
            <g key={`${depth}.${i}`}>
              <path d={d} className="axis" />
              {on[1] && <path d={d} className="limb limb-b" />}
              {on[0] && <path d={d} className="limb limb-a" />}
            </g>
          );
        })}
        {LEAVES.map((n, i) => (
          <text key={n} x={X(i)} y={TOP + 4 * GAP + 28} className={inside(a, n) || inside(b, n) ? "num--goal" : undefined}>
            {n}
          </text>
        ))}
        {([1, 0] as const).map((o) => {
          const i = LEAVES.indexOf(balls[o].p);
          const to = (j: number) => put(o, { p: LEAVES[clamp(j, 0, 15)] });
          return (
            <Grip
              key={o}
              svg={svg}
              x={X(i)}
              y={TOP + 4 * GAP + (o ? 88 : 52)}
              now={balls[o].p}
              min={0}
              max={15}
              kind={kinds[o]}
              label={`Centre of ball ${o + 1}`}
              move={(x) => to(Math.round(((x - 50) / (W - 100)) * 15))}
              nudge={(d) => to(i + d)}
            />
          );
        })}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "5.6em" } as React.CSSProperties}>
        <p className="big">
          {how === "same" ? (a.p === b.p ? "The same ball." : `The same ball. It has ${a.p} in the middle, and ${b.p} too.`) : how === "apart" ? "They have no number in common." : `${how === "a in b" ? "The first lies in the second" : "The second lies in the first"}.`}
        </p>
        <p>
          In the first are …, {some(a)}, …{how !== "same" && <> In the second are …, {some(b)}, …</>}{" "}
          {how === "apart" ? "Make one radius larger than the distance of the centres, and that ball will swallow the other." : "When two balls meet, the one that is not larger lies in the other, for each point of a ball is its centre."}
        </p>
      </div>
    </>
  );
}
