"use client";

import { useRef, useState, type CSSProperties } from "react";
import { clamp } from "../numbers";
import { Choose, Grip, signed } from "../kit";
import type { Vec } from "./lattices";
import { Arrow, Points, Table, pair, plane } from "./parts";
import { A, B, CHANGES, area, image, least, rebase, type Two } from "./squares";

const N = 8;
const P = plane(N, 30);
const START = [A, B];

/** A matrix with the square −5 in bases of the reader's choice, the parallelogram of a vector and its image, and the smallest one. */
export default function Integers() {
  const [at, choose] = useState(0);
  const [m, put] = useState<Two>(A);
  const [v, take] = useState<Vec>([1, 1]);
  const svg = useRef<SVGSVGElement>(null);
  const w = image(m, v);
  const now = Math.abs(area(m, v));
  const { v: best, size } = least(m);
  const move = (u: Vec) => take([clamp(u[0], -3, 3), clamp(u[1], -3, 3)]);
  const corners = [[0, 0], v, [v[0] + w[0], v[1] + w[1]], w] as Vec[];
  const zero = !v[0] && !v[1];
  return (
    <>
      <p>Choose a matrix and change the basis with whole numbers, as often as you like. Then drag v and look for the smallest parallelogram.</p>
      <Choose
        names={["begin with A", "begin with B"]}
        at={at}
        on={(i) => {
          choose(i);
          put(START[i]);
          take([1, 1]);
        }}
        label="The matrix to begin with"
      />
      <p className="hands__acts">
        <span className="lab">New basis:</span>
        {CHANGES.map((c, i) => {
          const next = rebase(m, i);
          return (
            <button key={c.name} type="button" className="btn" disabled={next.flat().some((e) => Math.abs(e) > 60)} onClick={() => put(next)}>
              {c.name}
            </button>
          );
        })}
      </p>
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${P.full} ${P.full}`} className="art art--square" role="group" aria-label="A vector, its image and the parallelogram between them">
          <svg viewBox={`0 0 ${P.full} ${P.full}`} width={P.full} height={P.full}>
            <path className="mg-box" d={`M${corners.map((c) => P.at(c).join(" ")).join("L")}Z`} />
            <Points n={N} p={P} on={() => false} />
            <Arrow from={P.at([0, 0])} to={P.at(w)} />
          </svg>
          <Arrow from={P.at([0, 0])} to={P.at(v)} kind="hop-a" />
          <Grip svg={svg} x={P.at(v)[0]} y={P.at(v)[1]} now={v[0]} min={-3} max={3} says={`${pair(v)}, area ${now}`} kind="a" label="The vector v" move={(x, y) => move(P.from(x, y))} nudge={(d, up) => move(up ? [v[0], v[1] + d] : [v[0] + d, v[1]])} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as CSSProperties}>
          <p>
            <i>M</i> = <Table label="The matrix now" rows={m.map((r) => r.map((e) => signed(e || 0)))} />
          </p>
          <p>
            <i>v</i> = {pair(v)}, <i>Mv</i> = {pair(w.map((e) => e || 0))}
            {w.some((e) => Math.abs(e) > N) && ", outside the drawing"}
          </p>
          <p className="big">{zero ? "Take a vector other than 0." : `The area is ${now}.`}</p>
          <p>
            {!zero && now === size
              ? `This is the smallest one. So your matrix is similar over the integers to ${size === 1 ? "A" : "B"}, whatever you have done.`
              : `The smallest area is ${size}${Math.max(...best.map(Math.abs)) > 3 ? `, but its vector ${pair(best)} is out of your reach. Go back with some of the steps.` : ". Can you find a vector for it?"}`}
          </p>
        </div>
      </div>
    </>
  );
}
