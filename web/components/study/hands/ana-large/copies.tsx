"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, graph } from "../ana-shared/plot";
import { dec } from "../numbers";
import { needle } from "./near";

const X = (t: number) => 60 + 6 * t;
const Y = (b: number) => 270 - 235 * b;

/** A narrow bright lamp and a wide one that is not quite as bright, copied again and again. */
export default function Copies() {
  const [k, setK] = useState(0);
  const [wide, setWide] = useState(10);
  const [dim, setDim] = useState(10);
  const high = 1 - dim / 1000;
  const n = 2 ** k;
  const share = needle(k, wide, high);
  const percent = share > 0.9995 ? "more than 99.9" : share < 0.0005 ? "less than 0.1" : dec(100 * share, 1);
  return (
    <>
      <p>
        The second lamp is <Scrub value={wide} min={2} max={20} px={16} label="How many times as wide the second lamp is" on={setWide} /> times as wide as the first and has the brightness <Scrub value={dim} min={1} max={100} px={8} label="How much darker the second lamp is, in thousandths" show={(v) => dec(1 - v / 1000, 3)} on={setDim} /> in its middle. Number of copies made: <Scrub value={k} min={0} max={14} px={20} label="The number of copies" on={setK} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 345" className="art art--square" role="img" aria-label={`The brightness along the strip after ${k} copies. The first lamp gives ${percent} per cent of the light.`}>
          <path className="axis" d="M10 270H450" />
          <path className="rl-wash" d={`${graph((t) => (1 + t * t) ** -n, X, Y, -8, 8, 400)}L${X(8)} 270H${X(-8)}Z`} />
          <path className="rl-a" d={graph((t) => (1 + t * t) ** -n, X, Y, -8, 8, 400)} />
          <path className="rl-wash--b" d={`${graph((t) => (high / (1 + (t / wide) ** 2)) ** n, (t) => X(t + 38), Y, -27, 27, 400)}L${X(65)} 270H${X(11)}Z`} />
          <path className="rl-b" d={graph((t) => (high / (1 + (t / wide) ** 2)) ** n, (t) => X(t + 38), Y, -27, 27, 400)} />
          <rect className="rl-wash" x="10" y="300" width={440 * share} height="26" />
          <rect className="rl-wash--b" x={10 + 440 * share} y="300" width={440 * (1 - share)} height="26" />
          <path className="axis" d="M230 294V332" />
        </svg>
        <Said tall="14em">
          <p className="big">The first lamp gives {percent} per cent of the light.</p>
          <p>The bar below shows the two shares, and its mark is at one half. The light of each lamp is the area under its whole curve. The picture cuts off the far ends, the numbers do not.</p>
          <p>
            In the picture each brightness is raised to the power {n}. In its middle the second lamp has now {high ** n < 0.0005 ? "less than 0.001" : dec(high ** n, 3)}, and the first still has 1.
          </p>
          <p>{share < 0.5 ? "The wide lamp leads. Make more copies." : "The bright lamp leads. Can you make the second lamp so wide that it wins after all these copies?"}</p>
        </Said>
      </div>
    </>
  );
}
