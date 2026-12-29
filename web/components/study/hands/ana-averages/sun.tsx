"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, graph, round } from "../ana-shared/plot";
import { climb, shade } from "./mass";

const [X, Y] = [(x: number) => 20 + 430 * x, (y: number) => 450 - 430 * y];

/** Light comes from the upper right along lines with the slope C. The steep places lie in the shade. */
export default function Sun() {
  const [c, setC] = useState(2);
  const dark = shade(climb, c);
  const long = dark.reduce((s, [a, b]) => s + b - a, 0);
  return (
    <>
      <div className="duo">
        <svg viewBox="0 0 470 470" className="art art--square" role="img" aria-label={`The hill, with ${dark.length} places in the shade`}>
          <path className="axis" d="M20 20V450H460" />
          <path className="rl-a" d={graph(climb, X, Y, 0, 1)} />
          {dark.map(([a, b], i) => (
            <g key={i}>
              <path className="rl-wash" d={`${graph(climb, X, Y, a, b, 40)}Z`} />
              <path className="rl-thin" d={`M${round(X(a))} ${round(Y(climb(a)))}L${round(X(b))} ${round(Y(climb(b)))}`} />
              <path className="rl-b" d={`M${round(X(a))} 450H${round(X(b))}`} />
            </g>
          ))}
        </svg>
        <Said tall="12em">
          <p>
            The rays have the slope <i>C</i> = <Scrub value={c} min={0.5} max={8} step={0.1} label="The slope of the rays" show={(v) => v.toFixed(1)} on={(v) => setC(Number(v.toFixed(1)))} />.
          </p>
          <p className="big">{dark.length ? `The shade has the length ${long.toFixed(3)}.` : "No point lies in the shade. Nowhere is the slope larger than C."}</p>
          <p>
            The hill rises by 1, so it can be at most 1/<i>C</i> = {(1 / c).toFixed(3)}.
          </p>
        </Said>
      </div>
      <p className="lab">Subtracting Cx makes these rays horizontal, and then it is the sun of the text. The orange pieces are the intervals of the shade.</p>
    </>
  );
}
