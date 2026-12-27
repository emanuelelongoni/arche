"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { far, rim, room, type Traveller } from "./balls";
import "./opens.css";

const ALL: Traveller[] = ["crow", "taxi", "king"];
const S = 170;
const [CX, CY] = [230, 200];
const path = (who: Traveller, s: number, x: number, y: number) => `M${rim(who, s).map(([u, v]) => `${(CX + (x + u) * S).toFixed(1)} ${(CY - (y + v) * S).toFixed(1)}`).join("L")}Z`;

/** A ball of one traveller with radius 1, a point q of the reader's, and the largest ball of another traveller around q that fits. */
export default function BallInBall() {
  const svg = useRef<SVGSVGElement>(null);
  const [[outer, inner], pick] = useState([0, 1]);
  const [[x, y], put] = useState([0.4, 0.3]);
  const go = (p: number, q: number) => put([clamp(Math.round(p * 20) / 20, -1.1, 1.1), clamp(Math.round(q * 20) / 20, -1.1, 1.1)]);
  // The steps are twentieths, so a point on the rim is met exactly, up to rounding.
  const s = room(ALL[outer], ALL[inner], 1, x, y);
  const [fits, onRim] = [s > 1e-9, Math.abs(far(ALL[outer], x, y) - 1) < 1e-9];
  const [crow, taxi, king] = ALL.map((who) => far(who, x, y));
  return (
    <>
      <p>All points nearer to p than 1, for</p>
      <Choose names={ALL.map((w) => `the ${w}`)} at={outer} on={(i) => pick([i, inner])} label="Whose large ball" />
      <p>Pull the point q. Around it stands the largest ball that fits, for</p>
      <Choose names={ALL.map((w) => `the ${w}`)} at={inner} on={(i) => pick([outer, i])} label="Whose small ball" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 400" className="art art--square" role="group" aria-label="A small ball in a large one">
          <path className="ball" d={path(ALL[outer], 1, 0, 0)} />
          {fits && <path className="ball ball--in" d={path(ALL[inner], s, x, y)} />}
          <circle cx={CX} cy={CY} r={4} />
          <text x={CX - 14} y={CY + 18} className="cap">
            p
          </text>
          <text x={CX + x * S + 14} y={CY - y * S - 10} className="cap">
            q
          </text>
          <Grip svg={svg} x={CX + x * S} y={CY - y * S} now={x} min={-1.1} max={1.1} says={`${dec(x)} to the right, ${dec(y)} up`} kind="a" label="The point q" move={(px, py) => go((px - CX) / S, (CY - py) / S)} nudge={(d, up) => (up ? go(x, y + d / 20) : go(x + d / 20, y))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{fits ? `There is room for the radius ${s < 0.01 ? "0.00…" : dec(Math.floor(s * 100 + 1e-9) / 100)}.` : onRim ? "Now q lies on the rim, and there is no room at all." : "Now q lies outside."}</p>
          <p>
            {fits
              ? "Any smaller radius will do as well. So the large ball surrounds q, whichever of the two one asks."
              : onRim
                ? "But a point on the rim has the distance 1. So it does not belong to the ball, and nothing is asked there."
                : "The ball need not surround a point that is not in it."}
          </p>
          <p>
            From p to q: the crow says {dec(crow)}, the taxi {dec(taxi)}, the king {dec(king)}, and the clerk {dec(Math.min(crow, 1))}.
          </p>
        </div>
      </div>
    </>
  );
}
