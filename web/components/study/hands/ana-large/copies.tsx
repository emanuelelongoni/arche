"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said } from "../ana-shared/plot";
import { dec } from "../numbers";
import { needle } from "./near";

const X = (t: number) => 44 + 3.7 * t;
const Y = (b: number) => 270 - 235 * b;
/** The nth power of a lamp with its middle at c, enlarged √n times in width. Fine enough that the areas can be compared. */
const curve = (b: (t: number) => number, n: number, c: number, r: number) =>
  "M" + Array.from({ length: 401 }, (_, i) => r * (i / 200 - 1)).map((u) => `${X(c + u).toFixed(3)} ${Y(b(u / Math.sqrt(n)) ** n).toFixed(3)}`).join("L");

/** A narrow bright lamp and a wide one that is not quite as bright, copied again and again. */
export default function Copies() {
  const [k, setK] = useState(0);
  const [wide, setWide] = useState(10);
  const [dim, setDim] = useState(10);
  const high = 1 - dim / 1000;
  const n = 2 ** k;
  const share = needle(k, wide, high);
  const percent = share > 0.9995 ? "more than 99.9" : share < 0.0005 ? "less than 0.1" : share !== 0.5 && dec(100 * share, 1) === dec(50, 1) ? `just ${share > 0.5 ? "over" : "under"} 50` : dec(100 * share, 1);
  const first = curve((t) => 1 / (1 + t * t), n, 0, 8);
  const second = curve((t) => high / (1 + (t / wide) ** 2), n, 58, 50);
  return (
    <>
      <p>
        The second lamp is <Scrub value={wide} min={2} max={20} px={16} label="How many times as wide the second lamp is" on={setWide} /> times as wide as the first and has the brightness <Scrub value={dim} min={1} max={100} px={8} label="The brightness of the second lamp in its middle" show={(v) => dec(1 - v / 1000, 3)} on={setDim} /> in its middle. Number of copies made: <Scrub value={k} min={0} max={14} px={20} label="The number of copies" on={setK} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 345" className="art art--square" role="img" aria-label={`The brightness along the two strips after ${k} copies, side by side. The first lamp gives ${percent} per cent of the light.`}>
          <path className="axis" d="M10 270H450" />
          <path className="rl-wash" d={`${first}V270H${X(-8)}Z`} />
          <path className="rl-a" d={first} />
          <path className="rl-wash--b" d={`${second}V270H${X(8)}Z`} />
          <path className="rl-b" d={second} />
          <rect className="rl-wash" x="10" y="300" width={440 * share} height="26" />
          <rect className="rl-wash--b" x={10 + 440 * share} y="300" width={440 * (1 - share)} height="26" />
          <path className="axis" d="M230 294V332" />
        </svg>
        <Said tall="14em">
          <p className="big">The first lamp gives {percent} per cent of the light.</p>
          <p>The bar below shows the two shares, and its mark is at one half. The light of each lamp is the area under its whole curve. The numbers and the bar use the whole light, also the far ends that the picture leaves out.</p>
          <p>
            The two strips are drawn side by side. In the picture each brightness is raised to the power {n}, and both curves are enlarged √{n} times in width, so that they do not shrink to lines. In its middle the second lamp has now {high ** n < 0.0005 ? "less than 0.001" : dec(high ** n, 3)}, and the first still has 1.
          </p>
          <p>{share < 0.5 ? "The wide lamp leads. Make more copies." : "The bright lamp leads. Can you make the second lamp so wide that it wins after all these copies?"}</p>
        </Said>
      </div>
    </>
  );
}
