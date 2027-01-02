"use client";

import { useRef, useState } from "react";
import { Choose, Grip, signed } from "../kit";
import { clamp } from "../numbers";
import type { P2 } from "./areas";
import { Low } from "./own-worth";
import { sweeps, worth } from "./worth";
import "./worth.css";

const FIELDS: { name: string; corners: P2[]; post: P2 }[] = [
  { name: "the triangle", corners: [[1, 1], [4, 2], [2, 5]], post: [0, 0] },
  { name: "a hollow meadow", corners: [[1, 0], [5, 1], [3, 2], [2, 5]], post: [6, 4] },
  { name: "the other way round", corners: [[1, 1], [2, 5], [4, 2]], post: [0, 0] },
  { name: "a crossing", corners: [[1, 1], [5, 5], [5, 1], [1, 5]], post: [3, 0] },
];
const X = (x: number) => 72 + 56 * x;
const Y = (y: number) => 346 - 56 * y;
const way = (ps: P2[]) => ps.map(([x, y], i) => `${i ? "L" : "M"}${X(x)} ${Y(y)}`).join("") + "Z";

/** One walks round a meadow and adds up what the triangles between the post O and the sides are worth. */
export default function OwnWalk() {
  const svg = useRef<SVGSVGElement>(null);
  const [low, weigh] = useState(1);
  const [at, pick] = useState(0);
  const [{ corners, post }, set] = useState(FIELDS[0]);
  const [seen, note] = useState<{ post: string; low: number; sum: number }[]>([]);
  const parts = sweeps(corners, post);
  const sum = parts.reduce((t, x) => t + worth(x, low), 0);
  const before = seen.filter((s) => s.low === low && s.post !== post.join());
  const put = (x: number, y: number) => {
    const next: P2 = [clamp(Math.round(x), -1, 7) || 0, clamp(Math.round(y), -1, 6) || 0];
    if (next.join() === post.join()) return;
    note([{ post: post.join(), low, sum }, ...seen.filter((s) => s.post !== post.join() || s.low !== low)].slice(0, 12));
    set({ corners, post: next } as (typeof FIELDS)[number]);
  };
  return (
    <>
      <Choose
        names={FIELDS.map((f) => f.name)}
        at={at}
        on={(i) => {
          pick(i);
          set(FIELDS[i]);
          note([]);
        }}
        label="The path"
      />
      <p>
        Pull the post <i>O</i>. Each side of the path forms a triangle with <i>O</i>. If the side runs to the left around <i>O</i>, it counts with the area of its triangle, and if it runs to the right, with <Low low={low} on={weigh} /> times this area.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 480 420" className="art art--square lap" role="group" aria-label={`A closed path with ${corners.length} corners, and the post O at ${signed(post[0])} and ${signed(post[1])}`}>
          <path className="lap__fine" d={[...Array(9)].map((_, i) => `M${X(i - 1)} ${Y(6)}V${Y(-1)}`).join("") + [...Array(8)].map((_, i) => `M${X(-1)} ${Y(i - 1)}H${X(7)}`).join("")} />
          {[1, -1].map((s) => corners.map((p, i) => parts[i] * s > 0 && <path key={`${s}${i}`} className={`slab slab-${s > 0 ? "a" : "b"}`} d={way([post, p, corners[(i + 1) % corners.length]])} />))}
          <path className="lap__way" d={way(corners)} />
          {corners.map((p, i) => {
            const q = corners[(i + 1) % corners.length];
            const l = Math.hypot(q[0] - p[0], q[1] - p[1]);
            const [ux, uy] = [(q[0] - p[0]) / l, -(q[1] - p[1]) / l];
            const [mx, my] = [X(p[0] + (q[0] - p[0]) * 0.62), Y(p[1] + (q[1] - p[1]) * 0.62)];
            return <path key={i} className="lap__way" d={`M${(mx - ux * 11 - uy * 6).toFixed(1)} ${(my - uy * 11 + ux * 6).toFixed(1)}L${mx.toFixed(1)} ${my.toFixed(1)}L${(mx - ux * 11 + uy * 6).toFixed(1)} ${(my - uy * 11 - ux * 6).toFixed(1)}`} />;
          })}
          <Grip svg={svg} kind="b" label="The post O" x={X(post[0])} y={Y(post[1])} now={post[0]} min={-1} max={7} says={`${signed(post[0])} and ${signed(post[1])}`} move={(x, y) => put((x - 72) / 56, (346 - y) / 56)} nudge={(d, up) => (up ? put(post[0], post[1] + d) : put(post[0] + d, post[1]))} />
          <text x={X(post[0])} y={Y(post[1]) + 32} className="cap">
            O
          </text>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">The sum is {signed(sum / 2)}.</p>
          <p>
            From <i>O</i> = ({signed(post[0])}, {signed(post[1])}) the sides give {parts.map((x) => signed(worth(x, low) / 2)).join(", ")}.
          </p>
          <p>{before.length ? <>From the posts before: {before.slice(0, 5).map((s) => signed(s.sum / 2)).join(", ")}.</> : <>Remember this sum, and go somewhere else.</>}</p>
        </div>
      </div>
    </>
  );
}
