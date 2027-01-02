"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { about, clamp, dec } from "../numbers";
import { GAPS, quotient } from "./ways";
import "./exchange.css";

const [L, S, M, U] = [40, 220, 170, 240]; // from 0 to 4, the heights enlarged
const R = 0.3;
const X = (x: number) => L + x * S;
const Y = (y: number) => M - y * U;
const XS = Array.from({ length: 601 }, (_, i) => i / 150);

/** Two points on the graph of a difference. A bound for the size of its slope bounds every quotient, for long and for short steps. */
export default function AllSteps() {
  const [i, setI] = useState(0);
  const [c, setC] = useState(1.5);
  const [x, setX] = useState(3);
  const svg = useRef<SVGSVGElement>(null);
  const { d, most } = GAPS[i];
  const grid = (v: number) => clamp(Math.round(v * 20) / 20, 0, 4);
  const q = x === c ? 0 : quotient(d, c, x);
  const inside = Math.abs(q) <= R + 1e-9;
  const cone = [0, 4].map((e) => `M${X(c)} ${Y(d(c))}L${X(e)} ${Y(d(c) + R * (e - c))}M${X(c)} ${Y(d(c))}L${X(e)} ${Y(d(c) - R * (e - c))}`).join("");
  return (
    <>
      <p>
        The curve is the difference <i>f</i><sub>m</sub> − <i>f</i><sub>n</sub> of two functions. In both cases its size is nowhere larger than 0.3. Pull <i>c</i> and <i>x</i>, close together and far apart.
      </p>
      <Choose names={GAPS.map((g) => g.name)} at={i} on={setI} label="What is close" />
      <svg ref={svg} viewBox="0 0 960 340" className="art" role="group" aria-label="The difference of two functions, and a chord of it">
        <clipPath id="steps-view"><rect x={L} y={10} width={4 * S} height={320} /></clipPath>
        <path className="axis" d={`M${L} ${M}H${X(4)}`} />
        <path className="guide" clipPath="url(#steps-view)" d={cone} />
        <path className="hop hop-a" d={`M${XS.map((t) => `${X(t).toFixed(1)} ${Y(d(t)).toFixed(1)}`).join("L")}`} />
        <path className="hop hop-b" d={`M${X(c)} ${Y(d(c))}L${X(x)} ${Y(d(x))}`} />
        <Grip svg={svg} x={X(x)} y={Y(d(x))} now={x} min={0} max={4} kind="b" label="The place x" move={(u) => setX(grid((u - L) / S))} nudge={(k) => setX(grid(x + k / 20))} />
        <Grip svg={svg} x={X(c)} y={Y(d(c))} now={c} min={0} max={4} kind="a" label="The place c" move={(u) => setC(grid((u - L) / S))} nudge={(k) => setC(grid(c + k / 20))} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        {x === c ? (
          <p>Here <i>x</i> = <i>c</i>, and there is no quotient. Pull one of the two away.</p>
        ) : (
          <>
            <p>The step from <i>c</i> to <i>x</i> goes {dec(Math.abs(x - c), 2)} to the {x > c ? "right" : "left"}.</p>
            <p className="big">Over this step the quotients of the two functions differ by {about(Math.abs(q), 3)}.</p>
          </>
        )}
        <p>
          {i === 0
            ? "The slopes differ nowhere by more than 0.3. So the curve never leaves the dotted wedge, and over the same step the two quotients never differ by more than 0.3, however short the step is."
            : `The heights are as close as before, but the slopes differ by up to ${dec(most, 1)}. ${x === c ? "" : inside ? "At this x the curve lies in the dotted wedge, and the quotients differ by no more than 0.3." : "At this x the curve lies outside the dotted wedge, and the quotients differ by more than 0.3."} Now look at the short step from 0 to 0.05.`}
        </p>
      </div>
    </>
  );
}
