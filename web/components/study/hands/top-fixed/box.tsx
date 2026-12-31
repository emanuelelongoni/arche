"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { factor } from "./near";

const S = 62;
// The image reaches as far as 4.5 to each side.
const X = (x: number) => 230 + 47 * x;
const Y = (y: number) => 170 - 2 * S * y;

const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);

/** All vectors of a length up to one in a ruler with a weight, and where one step carries them. */
export default function Box() {
  const [k, setK] = useState(4);
  const [w, setW] = useState(2);
  const K = k / 2;
  const h = 1 / w;
  const corners = [[1, h], [-1, h], [-1, -h], [1, -h]];
  const path = (c: number[][]) => "M" + c.map(([x, y]) => `${round(X(x))} ${round(Y(y))}`).join("L") + "Z";
  const s = factor(K, w);
  // Exactly the length is (w + k)/(2w).
  const g = gcd(w + k, 2 * w);
  const exact = 2 * w === g ? `${(w + k) / g}` : `${(w + k) / g}/${(2 * w) / g}`;
  const about = Math.abs(s * 100 - Math.round(s * 100)) < 1e-9 ? "" : `, about ${dec(s)}`;
  return (
    <>
      <p>
        The step takes (<i>x</i>, <i>y</i>) to (½<i>x</i> + <Scrub value={k} min={0} max={8} px={18} label="The number beside the diagonal, in halves" show={(v) => dec(v / 2, 1)} on={setK} /><i>y</i>, ½<i>y</i>). The length of a vector is the larger one of |<i>x</i>| and <Scrub value={w} min={1} max={16} px={14} label="The weight of the second coordinate" on={setW} /> · |<i>y</i>|.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 340" className="art art--square" role="img" aria-label={`The box of all vectors of length at most one, and its image, with lengths up to ${exact}${about}`}>
          <path className="axis" d={`M10 ${Y(0)}H450M${X(0)} 20V320`} />
          <path className="rl-wash" d={path(corners)} />
          <path className="rl-a" d={path(corners)} />
          <path className="rl-wash--b" d={path(corners.map(([x, y]) => [x / 2 + K * y, y / 2]))} />
          <path className="rl-b" d={path(corners.map(([x, y]) => [x / 2 + K * y, y / 2]))} />
        </svg>
        <Said tall="13em">
          <p className="big">{k < w ? "The image lies inside the box." : k === w ? "The image just touches the edge of the box." : "The image sticks out of the box."}</p>
          <p>
            The box holds all vectors of a length up to 1 in this ruler. After one step the longest of them has the length {exact}{about}.
          </p>
          <p>{k < w ? "So after each step a vector has at most this part of its length. How small can you make it?" : "Give the second coordinate more weight."}</p>
        </Said>
      </div>
    </>
  );
}
