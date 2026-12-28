"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import "../top-limits/opens.css";

const [CX, CY, S] = [230, 200, 175];
const RADII = [1, 0.75, 0.5, 0.25];
const NAMES = ["ε", "¾ ε", "½ ε", "¼ ε"];

/** The reader moves the centre a of a ball. It must reach back to x, and it must stay in the ball with the radius ε around x. */
export default function TwoTasks() {
  const svg = useRef<SVGSVGElement>(null);
  const [at, pick] = useState(0);
  const [[u, v], put] = useState([0.4, 0.2]);
  const r = RADII[at];
  const d = Math.hypot(u, v);
  const [reaches, stays] = [d < r - 1e-9, d + r <= 1 + 1e-9];
  const go = (p: number, q: number) => put([clamp(Math.round(p * 50) / 50, -1.1, 1.1), clamp(Math.round(q * 50) / 50, -1.1, 1.1)]);
  return (
    <>
      <p>The ball around x with radius ε lies in U. Pull the point a, which stands in for x. The ball around it shall have the radius</p>
      <Choose names={NAMES} at={at} on={pick} label="The radius around a" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 400" className="art art--square" role="group" aria-label="A ball around x, and one around a">
          <circle className="ball" cx={CX} cy={CY} r={S} />
          <circle className="ball ball--in" style={{ fillOpacity: 0.6 }} cx={CX + u * S} cy={CY - v * S} r={r * S} />
          <circle cx={CX} cy={CY} r={5} />
          <text x={CX - 16} y={CY + 6} className="cap">
            x
          </text>
          <text x={CX + u * S + 20} y={CY - v * S - 10} className="cap">
            a
          </text>
          <Grip svg={svg} x={CX + u * S} y={CY - v * S} now={u} min={-1.1} max={1.1} says={`${dec(d)} ε away from x`} kind="a" label="The point a" move={(px, py) => go((px - CX) / S, (CY - py) / S)} nudge={(k, up) => (up ? go(u, v + k / 50) : go(u + k / 50, v))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">{reaches && stays ? "It does both." : reaches ? "It reaches back to x, but it leaves the large ball." : stays ? "It stays inside, but it does not reach back to x." : "It does neither."}</p>
          <p>
            From x to a it is {dec(d)} ε. {reaches ? `That is less than the radius${stays ? "." : `, but the distance and the radius together are ${dec(d + r)} ε.`}` : "The radius is not greater than that."}
          </p>
          <p>
            {r > 0.5
              ? at
                ? "With this radius it depends on a. Near enough to x both go well, farther away the second fails first."
                : "With the full radius only a = x would do. And x need not belong to D."
              : "With at most half of ε the second can never fail before the first: if the ball contains x, it lies inside."}
          </p>
        </div>
      </div>
    </>
  );
}
