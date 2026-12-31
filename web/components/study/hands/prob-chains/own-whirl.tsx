"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { stays } from "./chains";
import "./chains.css";

const AT = [0, 1, 2].map((i) => [160 + 88 * Math.sin((2 * Math.PI * i) / 3), 128 - 88 * Math.cos((2 * Math.PI * i) / 3)]);
/** Three places, six chances in tenths, and what flows between them. */
export default function OwnWhirl() {
  const [on, set] = useState([5, 3, 6]);
  const [back, turn] = useState([2, 4, 3]);
  const p = [0, 1, 2].map((x) => [0, 1, 2].map((y) => (y === (x + 1) % 3 ? on[x] / 10 : y === (x + 2) % 3 ? back[x] / 10 : 1 - (on[x] + back[x]) / 10)));
  const pi = stays(p), up = on[0] * on[1] * on[2], down = back[0] * back[1] * back[2], net = pi[0] * p[0][1] - pi[1] * p[1][0];
  // what goes from x to y in one step; in balance the same number for both directions, without the rounding of pi
  const flow = (x: number, y: number) => (up === down ? (pi[x] * p[x][y] + pi[y] * p[y][x]) / 2 : pi[x] * p[x][y]);
  const arc = (x: number, y: number, w: number, bend: number, c: string) => {
    const [a, b] = [AT[x], AT[y]], d = Math.hypot(b[0] - a[0], b[1] - a[1]), e = [(b[0] - a[0]) / d, (b[1] - a[1]) / d], n = [e[1] * bend, -e[0] * bend];
    const q = (s: number, k: number) => [a[0] + e[0] * d * s + n[0] * k, a[1] + e[1] * d * s + n[1] * k], m = q(0.5, 0.75);
    return (
      <g key={`${x}${y}`}>
        <path className={c} style={{ strokeWidth: 1 + 60 * w }} d={`M${q(0.2, 0.5)}Q${q(0.5, 1)} ${q(0.8, 0.5)}`} />
        <path className="ch-axis" style={{ stroke: "var(--ink)" }} d={`M${m[0] - e[0] * 5 - e[1] * 9} ${m[1] - e[1] * 5 + e[0] * 9}L${m[0] + e[0] * 6} ${m[1] + e[1] * 6}L${m[0] - e[0] * 5 + e[1] * 9} ${m[1] - e[1] * 5 - e[0] * 9}`} />
      </g>
    );
  };
  const pull = (v: number[], other: number[], put: (v: number[]) => void, x: number, y: number) => (
    <Scrub value={v[x]} min={1} max={10 - other[x]} label={`tenths from ${x} to ${y}`} show={(k) => dec(k / 10, 1)} on={(k) => put(v.map((q, i) => (i === x ? k : q)))} />
  );
  return (
    <>
      <p className="ch-line">Forward: 0 to 1 {pull(on, back, set, 0, 1)}, 1 to 2 {pull(on, back, set, 1, 2)}, 2 to 0 {pull(on, back, set, 2, 0)}.<br />Backward: 0 to 2 {pull(back, on, turn, 0, 2)}, 2 to 1 {pull(back, on, turn, 2, 1)}, 1 to 0 {pull(back, on, turn, 1, 0)}.</p>
      <svg viewBox="0 0 320 230" className="art ch-small" role="img" aria-label={`Stationary shares about ${pi.map((x) => dec(x, 3)).join(", ")}. Surplus from 0 to 1 in each step: ${up === down ? "none" : `about ${dec(net, 4)}`}`}>
        {[0, 1, 2].map((x) => arc(x, (x + 1) % 3, flow(x, (x + 1) % 3), 46, "ch-a"))}
        {[0, 1, 2].map((x) => arc(x, (x + 2) % 3, flow(x, (x + 2) % 3), 14, "ch-b"))}
        {AT.map(([x, y], i) => <g key={i}><circle className="ch-soft" cx={x} cy={y} r={21} /><text className="ch-text" x={x} y={y + 5}>{dec(pi[i], 2)}</text></g>)}
      </svg>
      <p aria-live="polite">The numbers in the circles are the stationary shares, with 0 at the top, 1 at the right and 2 at the left. Forward the product of the chances is {dec(up / 1000, 3)}, backward {dec(down / 1000, 3)}. {up === down ? "They are equal: between any two places as much goes one way as the other." : `So there is a whirl ${up > down ? "forward" : "backward"}: on each side of the triangle about ${dec(Math.abs(net), 4)} more goes this way than back in each step.`}</p>
    </>
  );
}
