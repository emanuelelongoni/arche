"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { mean, told } from "./means";
import { own } from "./prices";
import "./inequalities.css";

const FAR = 20;
const [L, R] = [30, 446];
const X = (r: number) => L + ((r + FAR) / (2 * FAR)) * (R - L);
const NAMES: Record<string, string> = { "-1": "the harmonic mean, the price that Ben pays", "0": "the geometric mean", "1": "the arithmetic mean, the price that Anna pays", "2": "the quadratic mean, the root of the average square" };

/** All the means of the reader's five prices, by their exponent. */
export default function Ladder() {
  const { p } = own.use();
  const [r, setR] = useState(-1);
  const [least, most] = [Math.min(...p), Math.max(...p)];
  const same = least === most;
  const Y = (v: number) => (same ? 160 : 290 - ((v - least) / (most - least)) * 240);
  const rs = Array.from({ length: 161 }, (_, i) => -FAR + i * 0.25);
  const m = mean(p, r);
  return (
    <>
      <p>
        Your prices are {p.slice(0, 4).join(", ")} and {p[4]}. The exponent is <i>r</i> = <Scrub value={r} min={-FAR} max={FAR} step={0.5} px={7} label="The exponent of the mean" show={(v) => dec(v, 1).replace(".0", "")} on={setR} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 350" className="art art--square" role="img" aria-label={`The means of your prices for all exponents from −${FAR} to ${FAR}. ${same ? `All of them are ${most}` : `They climb from near ${least} to near ${most}`}`}>
          <path className="guide" d={`M${L} ${Y(most)}H${R}M${L} ${Y(least)}H${R}`} />
          <path className="axis" d={`M${L} 310H${R}`} />
          <path className="ai-line" d={`M${rs.map((v) => `${X(v).toFixed(1)} ${Y(mean(p, v)).toFixed(1)}`).join("L")}`} />
          {[-1, 0, 1, 2].map((v) => (
            <circle key={v} cx={X(v).toFixed(1)} cy={Y(mean(p, v)).toFixed(1)} r={4.5} className="ai-open" />
          ))}
          <path className="guide" d={`M${X(r).toFixed(1)} 310V${Y(m).toFixed(1)}`} />
          <circle cx={X(r).toFixed(1)} cy={Y(m).toFixed(1)} r={7} className="ai-full--b" />
          {[-20, -10, 0, 10, 20].map((v) => (
            <text key={v} x={X(v)} y={338}>
              {String(v).replace("-", "−")}
            </text>
          ))}
          {!same && (
            <>
              <text x={L} y={Y(most) - 9} className="ai-left">
                the highest price, {most}
              </text>
              <text x={R} y={Y(least) - 9} className="ai-right">
                the lowest price, {least}
              </text>
            </>
          )}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">The mean is {told(m)}.</p>
          <p>{NAMES[String(r)] ? `This is ${NAMES[String(r)]}.` : same ? "" : r > 2 ? "High exponents listen most to the dear months." : r < -1 ? "Low exponents listen most to the cheap months." : "This one has no name."}</p>
          <p>{same ? "All five prices are equal, and so all the means are this price." : "However far you go, no mean reaches the highest or the lowest price."}</p>
        </div>
      </div>
    </>
  );
}
