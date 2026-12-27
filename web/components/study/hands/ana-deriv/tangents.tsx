"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { POLYS, walk } from "./newton";
import "./deriv.css";

const [M, U] = [480, 150]; // three units to each side
const [T, W] = [230, 36];
const X = (x: number) => M + x * U;
const Y = (y: number) => T - y * W;
const far = (v: number) => (v < 5e-10 ? "below 0.000000001" : dec(v, v < 0.001 ? 9 : 4));

/** The reader chooses where to begin, and the tangents lead on: to a zero, to and fro, or nowhere. */
export default function Tangents() {
  const [i, setI] = useState(0);
  const [x, set] = useState(POLYS[0].first);
  const svg = useRef<SVGSVGElement>(null);
  const poly = POLYS[i];
  const { points, end } = walk(poly, x);
  const put = (v: number) => set(clamp(Math.round(v * 100) / 100, -2.8, 2.8));
  const graph = Array.from({ length: 401 }, (_, j) => -3 + (j * 6) / 400).filter((t) => Math.abs(poly.f(t)) < 6);
  const seen = points.slice(0, 9);
  const shown = points.slice(0, end.kind === "zero" ? Math.min(end.after + 1, 8) : 6);
  const name = end.kind === "zero" ? (Number.isInteger(end.zero) ? dec(end.zero, 0) : dec(end.zero, 6) + "…") : "";
  return (
    <>
      <p>Pull the start along the axis. At each point the page follows the tangent to the axis.</p>
      <Choose names={POLYS.map((p) => p.name)} at={i} on={(j) => (setI(j), set(POLYS[j].first))} label="The polynomial" />
      <svg ref={svg} viewBox="0 0 960 460" className="art" role="group" aria-label="The graph, and the tangents of the walk">
        <defs>
          <clipPath id="tangents-view">
            <rect x={0} y={0} width={960} height={460} />
          </clipPath>
        </defs>
        <g clipPath="url(#tangents-view)">
          <path className="axis" d={`M30 ${T}H930`} />
          <path className="hop hop-a" d={`M${graph.map((t) => `${X(t).toFixed(1)} ${Y(poly.f(t)).toFixed(1)}`).join("L")}`} />
          {seen.slice(0, -1).map((p, k) => Math.abs(p) < 50 && Math.abs(seen[k + 1]) < 50 && (
            <g key={k}>
              <path className="guide" d={`M${X(p)} ${T}V${Y(poly.f(p))}`} />
              <path className="touch" d={`M${X(p)} ${Y(poly.f(p))}L${X(seen[k + 1])} ${T}`} />
            </g>
          ))}
          {seen.slice(1).map((p, k) => (
            <circle key={k} className="dot-a" cx={X(p)} cy={T} r={5} />
          ))}
          {poly.zeros.map((z) => (
            <circle key={z} className={end.kind === "zero" && end.zero === z ? "found" : "hole"} cx={X(z)} cy={T} r={7} />
          ))}
        </g>
        {[-2, -1, 1, 2].map((t) => (
          <text key={t} x={X(t)} y={T + 30} textAnchor="middle">{dec(t, 0)}</text>
        ))}
        <Grip svg={svg} x={X(x)} y={T} now={x} min={-2.8} max={2.8} kind="b" label="The start" move={(u) => put((u - M) / U)} nudge={(d) => put(x + d / 100)} />
      </svg>
      <div className="duo">
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p>You begin at {dec(x, 2)}.</p>
          <p className="big">
            {end.kind === "zero" ? (end.after ? `The walk goes to ${name}` : `You begin at the zero ${name}.`) : end.kind === "level" ? "Here no step can be made." : "The walk goes to and fro for ever."}
            {end.kind === "zero" && end.after > 0 && (name.endsWith("…") ? "" : ".")}
          </p>
          <p>
            {end.kind === "level"
              ? `The slope at ${dec(points.at(-1)!, 2)} is 0, and the tangent never meets the axis.`
              : end.kind === "wanders"
                ? "It ends up jumping between places very close to 0 and to 1, and never hears of the zero near −1.77."
                : i === 1 && x > -0.8
                  ? "This start is far from the zero. A tangent that is nearly level threw the walk far away, and it came back by good luck."
                  : i === 2 && Math.abs(x) > 0.44 && Math.abs(x) < 0.58
                    ? "You are close to the place where the tangent is level. Move the start by a hundredth, and another zero may win."
                    : "Near the zero each distance is about a fixed number times the square of the one before, or even smaller."}
          </p>
        </div>
        {end.kind === "zero" && end.after > 0 && (
          <table className="steps-table">
            <thead>
              <tr>
                <th>step</th>
                <th>point</th>
                <th>distance</th>
              </tr>
            </thead>
            <tbody>
              {shown.map((p, k) => (
                <tr key={k}>
                  <td>{k}</td>
                  <td>{dec(p, 6)}</td>
                  <td>{far(Math.abs(p - end.zero))}</td>
                </tr>
              ))}
            </tbody>
          </table>
        )}
      </div>
    </>
  );
}
