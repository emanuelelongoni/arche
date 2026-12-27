"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { dec } from "../numbers";
import { Arrow, Axes, Board, OwnSquare, n1, plane } from "../ana-plane/parts";
import { LARGEST, STRAIGHT, SUM, apply, edge, norm, num, same, type Four, type Pair } from "../ana-plane/two";

const LENGTHS = [LARGEST, SUM, STRAIGHT];
const GIVEN: { name: string; A: Four }[] = [
  { name: "the matrix of the text", A: [1, 2, 3, -4] },
  { name: "a turn with a stretch", A: [2, -2, 2, 2] },
  { name: "a shear", A: [1, 4, 0, 1] },
];

/** A matrix of the reader's own, a way to measure, and a vector of length 1 that is led round the edge of the ball. */
export default function Stretch() {
  const [{ A, l, angle }, set] = useState({ A: GIVEN[0].A, l: 0, angle: 20 });
  const [left, right] = [useRef<SVGSVGElement>(null), useRef<SVGSVGElement>(null)];
  const how = LENGTHS[l];
  const most = norm(A, how);
  const p = plane(230, 180, 130);
  const q = plane(230, 180, 150 / Math.max(most, 1));
  /** The point of the edge in this direction, and exactly a corner where one is near. */
  const point = (a: number): Pair => {
    const u: Pair = [Math.cos((a * Math.PI) / 180), Math.sin((a * Math.PI) / 180)];
    const on: Pair = [u[0] / how.of(u), u[1] / how.of(u)];
    return (how.corners ?? [[1, 0], [0, 1], [-1, 0], [0, -1]] as Pair[]).find((c) => Math.hypot(c[0] - on[0], c[1] - on[1]) < 0.045) ?? on;
  };
  const x = point(angle);
  const y = apply(A, x);
  const now = how.of(y);
  const reached = Math.abs(now - most) < 0.005 * Math.max(1, most);
  const turn = (a: number) => set((s) => ({ ...s, angle: Math.round((a + 360) % 360) }));
  const [px, py] = p.at(x);
  const [a, b, c, d] = A.map(Math.abs);
  return (
    <>
      <p>Your own matrix, and your own length. Lead the vector on the left round the edge of the ball, and look for the longest image.</p>
      <div className="pl-sum">
        <i>A</i> = <OwnSquare of={A} on={(M) => set((s) => ({ ...s, A: M }))} min={-5} max={5} name="A" />
        <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.A, A))} on={(i) => set((s) => ({ ...s, A: GIVEN[i].A }))} label="A matrix to begin with" />
      </div>
      <Choose names={LENGTHS.map((k) => k.name)} at={l} on={(i) => set((s) => ({ ...s, l: i }))} label="The length" />
      <div className="duo duo--even">
        <Board box={left} h={360} label="All vectors of length at most 1" over={<Grip svg={left} x={px} y={py} now={angle} min={0} max={360} says={`(${dec(x[0])}, ${dec(x[1])})`} kind="a" label="A vector of length 1" move={(u, v) => turn((Math.atan2(180 - v, u - 230) * 180) / Math.PI)} nudge={(k) => turn(angle + k * 5)} />}>
          <Axes p={p} h={360} />
          <path className="pl-fill" d={p.ball(how)} />
          <Arrow p={p} to={x} />
        </Board>
        <Board box={right} h={360} label="Their images, and the smallest ball that holds them">
          <Axes p={q} h={360} />
          {most > 0 && <path className="pl-fill pl-fill--none" d={q.ball(how, [0, 0], most)} />}
          <path className="pl-fill" d={`${q.path(edge(how).map((v) => apply(A, v)))}Z`} />
          <Arrow p={q} to={y} />
          <circle cx={n1(q.at(y)[0])} cy={n1(q.at(y)[1])} r={7} className={reached && most > 0 ? "found" : "dot-a"} />
        </Board>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        <p className="big">
          ({num(x[0])},&nbsp;{num(x[1])}) goes to ({num(y[0])},&nbsp;{num(y[1])}), and the length 1 becomes {num(now)}.
        </p>
        <p>
          {most === 0 ? "Your matrix sends everything to 0, and its norm is 0." : reached ? `No image is longer. The norm of your matrix for this length is ${num(most)}.` : "There is a longer image. It touches the broken line."}{" "}
          {l === 0 ? `The rows have the sums ${dec(a + b, 0)} and ${dec(c + d, 0)}, taken without signs.` : l === 1 ? `The columns have the sums ${dec(a + c, 0)} and ${dec(b + d, 0)}, taken without signs.` : "Neither the rows nor the columns alone tell this norm."}
        </p>
      </div>
    </>
  );
}
