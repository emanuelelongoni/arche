"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { dec } from "../numbers";
import { cis, type C } from "./leash";
import { north, south } from "./flat";
import "./wind.css";

const [R, Y, N, A] = [80, 145, 24, 34];
const [L, W, TRACK] = [80, 480, 320];
const KS = [-2, -1, 0, 1, 2];

function Arrow({ x, y, d, k }: { x: number; y: number; d: C; k: string }) {
  const [u, v] = [x + A * d[0], y - A * d[1]];
  const [a, b] = [-0.85, 0.5];
  const wing = (s: number) => `${(u + 8 * (d[0] * a - d[1] * s * b)).toFixed(1)} ${(v - 8 * (d[1] * a + d[0] * s * b)).toFixed(1)}`;
  return <path className={k} d={`M${x.toFixed(1)} ${y.toFixed(1)}L${u.toFixed(1)} ${v.toFixed(1)}M${wing(1)}L${u.toFixed(1)} ${v.toFixed(1)}L${wing(-1)}`} />;
}

/** The same wind on the equator in the two flat pictures. */
export default function Wind() {
  const [i, setI] = useState(2);
  const [at, setAt] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  const k = KS[i];
  const move = (n: number) => setAt(Math.min(N, Math.max(0, Math.round(n))));
  const pictures: [number, string, typeof north][] = [
    [165, "northern picture", north],
    [475, "southern picture", south],
  ];
  return (
    <>
      <p>Choose how often w turns while the place goes once around the equator. Then pull the place, and follow the arrow in both pictures.</p>
      <Choose names={KS.map((x) => dec(x, 0))} at={i} on={setI} label="Turns of w" />
      <svg ref={svg} viewBox="0 0 640 360" className="art wind" role="group" aria-label="Arrows on the rims of the two pictures">
        {pictures.map(([cx, name, f]) => (
          <g key={name}>
            <circle className="rim" cx={cx} cy={Y} r={R} />
            {Array.from({ length: N }, (_, j) => j)
              .filter((j) => j !== at % N && j % 2 === 0)
              .map((j) => {
                const z = cis(j / N);
                return <Arrow key={j} k="other" x={cx + R * z[0]} y={Y - R * z[1]} d={f(k, j / N)} />;
              })}
            <Arrow k="chosen" x={cx + R * cis(at / N)[0]} y={Y - R * cis(at / N)[1]} d={f(k, at / N)} />
            <circle className="place" cx={cx + R * cis(at / N)[0]} cy={Y - R * cis(at / N)[1]} r="6" />
            <text x={cx} y={284} textAnchor="middle">
              {name}
            </text>
          </g>
        ))}
        <path className="guide" d={`M${L} ${TRACK}H${L + W}`} />
        <Grip svg={svg} x={L + (W * at) / N} y={TRACK} now={at * 15} min={0} max={360} says={`${at * 15} degrees`} kind="b" label="The place on the equator" move={(x) => move(((x - L) * N) / W)} nudge={(d) => move(at + d)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.2em" } as React.CSSProperties}>
        <p className="big">
          Turns in the north {dec(1 + k, 0)}, in the south {dec(1 - k, 0)}
        </p>
        <p>{k === 1 || k === -1 ? "One picture can be filled without a calm place. In the other one some place is calm." : "In both pictures some place is calm, wherever the wind blows inside."} The sum is 2.</p>
      </div>
    </>
  );
}
