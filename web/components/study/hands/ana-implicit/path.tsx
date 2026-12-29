"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp } from "../numbers";
import { Said, graph, round } from "../ana-shared/plot";
import { angle, height, path, rise, steep } from "./climbs";

const [CX, CY, ONE] = [470, 225, 215];
const X = (x: number) => CX + ONE * x;
const Y = (y: number) => CY - ONE * y;
const LINES = [2380, 2320, 2240, 2140, 2020, 1880, 1720];

/** A walk along a path on a map with contour lines; the contour line through the walker is drawn as well. */
export default function Path() {
  const [x, setX] = useState(-1.2);
  const svg = useRef<SVGSVGElement>(null);
  const y = path(x);
  const h = height(x, y);
  const r = Math.sqrt((2400 - h) / 400);
  const [turn, s] = [angle(x), steep(x)];
  const put = (v: number) => setX(clamp(Math.round(v * 100) / 100, -2, 2));
  const touches = turn < 2;
  const [p, q] = rise(x, y);
  const l = Math.hypot(p, q);
  return (
    <>
      <svg ref={svg} viewBox="0 0 960 460" className="art" role="group" aria-label="A map of a mountain with a path and a walker">
        <clipPath id="ip-map">
          <rect x={0} y={0} width={960} height={460} />
        </clipPath>
        <g clipPath="url(#ip-map)">
        {LINES.map((c) => {
          const a = Math.sqrt((2400 - c) / 400);
          return <ellipse key={c} className="rl-thin" cx={X(0.1)} cy={Y(0.55)} rx={round(1.5 * ONE * a)} ry={round(ONE * a)} />;
        })}
        <circle className="rl-dot--ink" cx={X(0.1)} cy={Y(0.55)} r={3} />
        <ellipse className="rl-a" cx={X(0.1)} cy={Y(0.55)} rx={round(1.5 * ONE * r)} ry={round(ONE * r)} />
        </g>
        <path className="rl-b" d={graph(path, X, Y, -2.1, 2.1)} />
        <path className="rl-dash" d={`M${round(X(x))} ${round(Y(y))}L${round(X(x + (0.35 * p) / l))} ${round(Y(y + (0.35 * q) / l))}`} />
        <Grip svg={svg} x={X(x)} y={Y(y)} now={x} min={-2} max={2} kind="b" label="The walker on the path" move={(px) => put((px - CX) / ONE)} nudge={(d) => put(x + d * 0.02)} />
      </svg>
      <Said tall="5.5em">
        <p className="big">{touches ? "The path touches your contour line." : `The path crosses your contour line at an angle of ${Math.round(turn)}°.`}</p>
        <p>
          You are at {Math.round(h).toLocaleString("en-US")} metres. {touches ? "To both sides the path goes down." : s > 0 ? "To the right it still goes up." : "To the right it goes down."}
        </p>
      </Said>
      <p className="lab">Pull the walker. The dark ellipse is the contour line through this place. The dashed line points straight uphill.</p>
    </>
  );
}
