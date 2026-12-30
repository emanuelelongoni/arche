"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { factor } from "./near";

const S = 62;
const X = (x: number) => 230 + S * x;
const Y = (y: number) => 170 - 2 * S * y;

/** All vectors of the length one in a ruler with a weight, and where one step carries them. */
export default function Box() {
  const [k, setK] = useState(4);
  const [w, setW] = useState(2);
  const K = k / 2;
  const h = 1 / w;
  const corners = [[1, h], [-1, h], [-1, -h], [1, -h]];
  const path = (c: number[][]) => "M" + c.map(([x, y]) => `${round(X(x))} ${round(Y(y))}`).join("L") + "Z";
  const s = factor(K, w);
  return (
    <>
      <p>
        The step takes (<i>x</i>, <i>y</i>) to (½<i>x</i> + <Scrub value={k} min={0} max={8} px={18} label="The number beside the diagonal, in halves" show={(v) => dec(v / 2, 1)} on={setK} /><i>y</i>, ½<i>y</i>). The length of a vector is the larger one of |<i>x</i>| and <Scrub value={w} min={1} max={16} px={14} label="The weight of the second coordinate" on={setW} /> · |<i>y</i>|.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 340" className="art art--square" role="img" aria-label={`The box of all vectors of length at most one, and its image, with lengths up to ${dec(s)}`}>
          <path className="axis" d={`M10 ${Y(0)}H450M${X(0)} 20V320`} />
          <path className="rl-wash" d={path(corners)} />
          <path className="rl-a" d={path(corners)} />
          <path className="rl-wash--b" d={path(corners.map(([x, y]) => [x / 2 + K * y, y / 2]))} />
          <path className="rl-b" d={path(corners.map(([x, y]) => [x / 2 + K * y, y / 2]))} />
        </svg>
        <Said tall="13em">
          <p className="big">{s < 1 ? "The image lies inside the box." : s === 1 ? "The image just touches the edge of the box." : "The image sticks out of the box."}</p>
          <p>
            The box holds all vectors of a length up to 1 in this ruler. After one step the longest of them has the length {dec(s)}.
          </p>
          <p>{s < 1 ? "So each step shrinks every vector at least by this factor. How small can you make it?" : "Give the second coordinate more weight."}</p>
        </Said>
      </div>
    </>
  );
}
