"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, graph } from "../ana-shared/plot";

const nth = (n: number) => `${n}${n % 100 > 10 && n % 100 < 14 ? "th" : (["th", "st", "nd", "rd"][n % 10] ?? "th")}`;
const X = (x: number) => 230 + 190 * x;
const Y = (v: number) => 250 - 190 * v;

/** The zero polynomial to the left of a point and a power to the right: which derivatives fit together? */
export default function Seam() {
  const [k, setK] = useState(3);
  const [j, setJ] = useState(1);
  // The jth derivative of x^k is c x^(k-j). It is drawn on a scale on which it is 1 at x = 1.
  const c = j > k ? 0 : Array.from({ length: j }, (_, i) => k - i).reduce((a, b) => a * b, 1);
  const fits = j < k;
  return (
    <>
      <p>
        To the left of the seam and at the seam the function is 0, to the right it is <i>x</i> to the power <Scrub value={k} min={1} max={7} px={26} label="The power on the right" on={setK} />. The picture shows{" "}
        <Scrub value={j} min={0} max={9} px={22} label="Which derivative is shown" show={(v) => (v === 0 ? "the function itself" : `the ${nth(v)} derivative`)} on={setJ} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 290" className="art art--square" role="img" aria-label={`${j === 0 ? "The function" : `Its ${nth(j)} derivative`} on both sides of the seam`}>
          <path className="axis" d="M20 250H440" />
          <path className="rl-dash" d="M230 40V270" />
          <path className="rl-b" d="M30 250H230" />
          <path className="rl-a" d={graph((x) => (c === 0 ? 0 : x ** (k - j)), X, Y, 0, 1, 80)} />
          {j === k && <circle className="rl-open" cx={230} cy={60} r={6} />}
          {j >= k && <circle className="rl-open" cx={230} cy={250} r={6} />}
          <text x={X(1)} y={272} textAnchor="middle">
            x = 1
          </text>
          {j <= k ? (
            <text x={440} y={48} className="rl-right">
              {c}
            </text>
          ) : null}
        </svg>
        <Said tall="13em">
          <p className="big">{fits ? "Here both sides fit together." : j === k ? `Here is a jump, from 0 to ${c}.` : "Both sides are 0, but at the seam there is nothing."}</p>
          <p>
            {fits
              ? `${j === 0 ? "The function goes" : "The derivative goes"} to 0 from the right, and it is 0 on the left. Go on to the next derivative.`
              : j === k
                ? `The ${nth(k)} derivative is the first whose limits from the two sides differ. At the seam itself it does not exist, nor does any later one. A function whose derivatives are all continuous cannot have this seam.`
                : `At the seam the ${nth(k)} derivative does not exist, and so none of the later ones does either.`}
          </p>
          <p>The vertical scale changes with the order. At <i>x</i> = 1 the value is {c}.</p>
        </Said>
      </div>
    </>
  );
}
