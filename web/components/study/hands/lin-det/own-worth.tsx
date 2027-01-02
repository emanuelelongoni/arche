"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept, signed } from "../kit";
import { clamp } from "../numbers";
import { excess, worth } from "./worth";
import "./worth.css";

/** What a lower box of height 1 is worth. The tool that walks round a meadow takes it over. */
export const mine = kept({ low: 1 });
const own = kept({ h: 3, k: -2 });
const PICKS = [
  { name: "3 and −2", h: 3, k: -2 },
  { name: "the two squares", h: 1, k: -1 },
  { name: "both above", h: 1, k: 2 },
  { name: "both below", h: -2, k: -1 },
];
const [X0, Y0, SX, SY] = [240, 214, 36, 21];
const X = (h: number) => X0 + h * SX;
const Y = (d: number) => Y0 - d * SY;

/** How much a lower box is worth, as a number to pull. */
export const Low = () => {
  const { low } = mine.use();
  return <Scrub value={low} min={-1.5} max={1.5} step={0.25} px={18} label="The worth of a lower box of height 1" on={(low) => mine.set({ low })} />;
};

/** The worth of a parallelogram over the height of its box, for two vectors w and w′ and for their sum. */
export default function OwnWorth() {
  const svg = useRef<SVGSVGElement>(null);
  const { low } = mine.use();
  const { h, k } = own.use();
  const [p, q, r, e] = [worth(h, low), worth(k, low), worth(h + k, low), excess(h, k, low)];
  const grip = (one: "h" | "k", at: number) => {
    const put = (x: number) => own.set({ [one]: clamp(Math.round(x), -3, 3) || 0 });
    return { x: X(at), y: Y0, now: at, min: -3, max: 3, says: `height ${signed(at)}`, move: (x: number) => put((x - X0) / SX), nudge: (d: number) => put(at + d) };
  };
  const stem = (at: number, of: number, kind: string) => <path className={`hop hop-${kind}`} d={`M${X(at)} ${Y0}V${Y(of)}`} />;
  return (
    <>
      <p>
        An upper box of height 1 is worth 1, and a lower one is worth <Low />. Pull this number, and pull the heights of <i>w</i> and <i>w</i>′ along the line. Or begin with
      </p>
      <Choose names={PICKS.map((g) => g.name)} at={PICKS.findIndex((g) => g.h === h && g.k === k)} on={(i) => own.set({ h: PICKS[i].h, k: PICKS[i].k })} label="Heights to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 480 420" className="art art--square worth" role="group" aria-label={`The worth over the height: ${signed(p)} at ${signed(h)}, ${signed(q)} at ${signed(k)}, ${signed(r)} at ${signed(h + k)}`}>
          <path className="axis" d={`M10 ${Y0}H470M${X0} 10V410`} />
          <path className="axis" d={[...Array(13)].map((_, i) => `M${X(i - 6)} ${Y0 - 4}v8`).join("")} />
          <path className="curve worth__way" d={`M${X(-6)} ${Y(worth(-6, low)).toFixed(1)}L${X0} ${Y0}L${X(6)} ${Y(6)}`} />
          <text x={468} y={Y0 + 26} style={{ textAnchor: "end" }}>
            height
          </text>
          <text x={X0 + 12} y={24} data-start="">
            worth
          </text>
          {stem(h, p, "a")}
          {stem(k, q, "b")}
          {e !== 0 && <path className="worth__gap" d={`M${X(h + k)} ${Y(r)}V${Y(p + q)}`} />}
          <path className="guide" d={`M${X(h)} ${Y(p)}L${X(h + k)} ${Y(p + q)}L${X(k)} ${Y(q)}`} />
          <circle cx={X(h)} cy={Y(p)} r={5} className="dot-a" />
          <circle cx={X(k)} cy={Y(q)} r={5} className="dot-b" />
          <circle cx={X(h + k)} cy={Y(p + q)} r={8} className="hole" />
          <circle cx={X(h + k)} cy={Y(r)} r={4.5} className="worth__sum" />
          <text x={X(h)} y={p < 0 ? Y0 - (h === k ? 38 : 16) : Y0 + (h === k ? 54 : 32)} className="cap">
            w
          </text>
          <text x={X(k)} y={q < 0 ? Y0 - 16 : Y0 + 32} className="cap">
            w′
          </text>
          <Grip svg={svg} kind="a" label="The height of the box for w" {...grip("h", h)} />
          <Grip svg={svg} kind="b" label="The height of the box for w′" {...grip("k", k)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{e ? `The sum is ${Math.abs(e)} too ${e > 0 ? "large" : "small"}.` : "Here the worths add up."}</p>
          <p>
            The box for <i>w</i> ends at {signed(h)} and is worth {signed(p)}. The box for <i>w</i>′ ends at {signed(k)} and is worth {signed(q)}. Together this is {signed(p + q)}, the open ring.
          </p>
          <p>
            The box for <i>w</i> + <i>w</i>′ ends at {signed(h + k)} and is worth {signed(r)}, the black dot.
          </p>
        </div>
      </div>
    </>
  );
}
