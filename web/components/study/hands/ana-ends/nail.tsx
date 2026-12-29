"use client";

import { useRef, useState } from "react";
import { dec } from "../numbers";
import { One, Pull, Say, back, graph, scale } from "./draw";
import { follows } from "./rope";

const X = scale(0, 1, 30, 570);
const Y = scale(0, 1, 230, 30);
/** The weakest pull (as a power of ten) for which the place still follows by a tenth. */
const tenth = (x: number) => {
  let [low, high] = [0, 300];
  for (let k = 0; k < 40; k++) {
    const mid = (low + high) / 2;
    if (follows(10 ** -mid, x) > 0.1) low = mid;
    else high = mid;
  }
  return Math.ceil(high);
};

/** The rope at rest whose lower end is nailed 1 aside, and the small pull there. */
export default function Nail() {
  const svg = useRef<SVGSVGElement>(null);
  const [k, small] = useState(3);
  const [x, put] = useState(0.1);
  const eps = 10 ** -k;
  const f = follows(eps, x);
  const need = tenth(x);
  return (
    <>
      <p>The nail on the left is moved by 1. Make the pull <i>ε</i> at the nail smaller, and move the place that you watch.</p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 270" className="art" role="group" aria-label={`The place ${dec(x)} follows by ${dec(f)}`}>
          <path className="axis" d="M30 230H570" />
          {/* close to the nail the curve falls fast, so there are more points */}
          <path className="pl-a" d={graph((s) => follows(eps, s ** 4), 0, 1, (s) => X(s ** 4), Y, 240)} />
          <circle cx={30} cy={30} r={7} className="found" />
          <text x={44} y={36} data-start="">
            the nail
          </text>
          <path className="guide" d={`M${X(x).toFixed(1)} 230V${Y(f).toFixed(1)}`} />
          <circle cx={X(x).toFixed(1)} cy={Y(f).toFixed(1)} r={5} className="dot-a" />
          <One svg={svg} along="x" x={X(x)} y={230} v={x} lo={0.01} hi={0.99} step={0.01} to={back(0, 1, 30, 570)} kind="b" label="The place that you watch" on={put} />
        </svg>
        <Say tall="10em">
          <p className="big">
            The place {dec(x)} follows by {dec(f, 3)}.
          </p>
          <p>
            {f <= 0.1 ? "That is less than a tenth of what the nail does. The rope hardly feels it there. " : ""}
            To get this place below a tenth it takes <i>ε</i> = 10<sup>−{need}</sup> or less. The nail loses its hold, but slowly, as a logarithm grows.
          </p>
        </Say>
      </div>
      <Pull
        name="How small the pull at the nail is, as a power of ten"
        says={
          <>
            <i>ε</i> = 10<sup>−{k}</sup>
          </>
        }
        value={k}
        min={1}
        max={40}
        step={1}
        on={small}
      />
    </>
  );
}
