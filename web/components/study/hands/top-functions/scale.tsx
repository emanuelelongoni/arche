"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { height, lines } from "./lines";
import "./scale.css";

const [L, W, TOP, H] = [110, 420, 24, 170];
const [MAP, DEEP, RULE] = [226, 60, 312];
const ROUNDS = [1, 2, 3, 4, 5, 7];
// The sea A consists of all x ≤ −1/20, so that it lies in U(0), left of the first line.
const SHORE = -1 / 20;
const X = (p: number) => L + W * p;
const Y = (h: number) => TOP + H * (1 - h);

/** A row of contour lines between sea and summit, seen from above, and the mountain that belongs to it, seen from the side. */
export default function Scale() {
  const [at, choose] = useState(1);
  const [q, setQ] = useState(0.5);
  const svg = useRef<SVGSVGElement>(null);
  const n = ROUNDS[at];
  const p = lines(n, q);
  const fine = lines(10, q);
  const touch = q === 0 || q === 1;
  const mid = Math.round(height(n, q, 0.5) * 2 ** n);
  const move = (v: number) => setQ(clamp(Math.round(v * 20) / 20, 0, 1));
  const steps = p.slice(1).map((x, k) => ({ from: p[k], to: x, h: (k + 1) / 2 ** n }));
  return (
    <>
      <p>Each round puts one new line in every gap. The steps show how much is known of the heights so far. {touch ? "Now the point is at an end of its way, and lines lie on top of each other. The thin line shows the heights that come out in the end, with a jump." : "The thin line joins the places of the lines after ten rounds. Near an end of the way it can be so steep that one cannot tell the lines apart on the screen, although no two of them are the same."} The sea A ends a little to the left of the first line. Pull the first new line: all later ones divide their gaps in the same way.</p>
      <Choose names={ROUNDS.map((r) => (r === 1 ? "1 round" : `${r} rounds`))} at={at} on={choose} label="How many rounds" />
      <svg ref={svg} viewBox="0 0 640 340" className="art scale" role="group" aria-label="Contour lines from above, and the mountain from the side">
        <path className="guide" d={`M40 ${Y(0)}H600M40 ${Y(1)}H600`} />
        <path className="true" d={touch ? `M40 ${Y(0)}H${X(q) - 5}M${X(q)} ${Y(1)}H600` : `M40 ${Y(0)}L${fine.map((x, k) => `${X(x)} ${Y(k / 1024).toFixed(2)}`).join("L")}H600`} />
        {steps.map((s, i) => (s.to > s.from ? <path key={i} className="step" d={`M${X(s.from)} ${Y(s.h)}H${X(s.to)}`} /> : null))}
        {touch && <circle className="open" cx={X(q)} cy={Y(0)} r={5} />}
        {touch && <circle className="full" cx={X(q)} cy={Y(1)} r={5} />}
        <rect className="sea" x={40} y={MAP} width={X(SHORE) - 40} height={DEEP} />
        <rect className="summit" x={L + W} y={MAP} width={600 - L - W} height={DEEP} />
        {p.map((x, i) => (
          <path key={i} className="contour" d={`M${X(x)} ${MAP}v${DEEP}`} />
        ))}
        <text x={34} y={Y(0) + 5} textAnchor="end">
          0
        </text>
        <text x={34} y={Y(1) + 5} textAnchor="end">
          1
        </text>
        <text x={64} y={MAP + 35} textAnchor="middle">
          A
        </text>
        <text x={565} y={MAP + 35} textAnchor="middle">
          B
        </text>
        <Grip svg={svg} x={X(q)} y={RULE} now={Math.round(q * 100)} min={0} max={100} says={dec(q)} kind="b" label="Where a new line lies in its gap" move={(x) => move((x - L) / W)} nudge={(d) => move(q + d * 0.05)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        <p className="big">{touch ? "The lines touch. There is a cliff: at one point the height is 1, and just to its left it is 0." : `The heights are known up to 1/${2 ** n}.`}</p>
        <p>{touch ? "The sets are still nested, but at one point many lines lie on top of each other." : `Halfway between the first line and the last one the height is from ${mid - 1}/${2 ** n} to ${mid}/${2 ** n}.`}</p>
      </div>
    </>
  );
}
