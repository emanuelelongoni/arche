"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { meets, onEdges, through, way, type V3 } from "./wedge";
import "./wedge.css";

const CUBE: [V3, V3][] = [];
for (let i = 0; i < 8; i++) for (const b of [1, 2, 4]) if (!(i & b)) CUBE.push([i, i | b].map((n) => [n & 1, (n >> 1) & 1, n >> 2]) as [V3, V3]);
const EDGES: [V3, V3][] = [[[0, 0, 1], [1, 0, 1]], [[1, 0, 0], [1, 1, 0]], [[0, 1, 0], [0, 1, 1]]];
const FAMILY = [-6, -2.5, -1.2, -0.6, -0.25, 0.15, 0.3, 0.45, 0.55, 0.7, 0.85, 1.2, 1.6, 2.2, 3.4, 7];

/** Three edges of a cube, the line that meets them through a chosen point, and a fourth line through a corner. */
export default function Cube() {
  const [mode, setMode] = useState(0);
  const [k, slide] = useState(-6);
  const [c, tilt] = useState(1);
  const [turn, setTurn] = useState(20);
  const w = (turn * Math.PI) / 180;
  const P = (p: number[]): [number, number] => {
    const [x, y, z] = p.map((q) => q - 0.5);
    const [u, v] = [x * Math.cos(w) - y * Math.sin(w), x * Math.sin(w) + y * Math.cos(w)];
    return [u * 78, v * 30 - z * 72];
  };
  const long = ([p, q]: V3[], m = 2.2) => {
    const d = p.map((x, i) => q[i] - x);
    const n = Math.hypot(...d);
    const mid = p.map((x, i) => (x + q[i]) / 2);
    // stay near the cube
    const t = d.reduce((s, x, i) => s + ((0.5 - mid[i]) * x) / n, 0);
    const o = mid.map((x, i) => x + (t * d[i]) / n);
    return way([P(o.map((x, i) => x - (m * d[i]) / n)), P(o.map((x, i) => x + (m * d[i]) / n))]);
  };
  const a = k / 10;
  const spots = onEdges(a);
  const ts = meets(c);
  const four = ts.map((t) => through([t, t, c * t]));
  const lines = mode ? four : [a];
  const missing = mode ? [] : spots;
  return (
    <>
      <Choose names={["three lines", "a fourth line"]} at={mode} on={setMode} label="What to look at" />
      <div className="duo">
        <svg viewBox="-130 -130 260 260" className="lw" style={{ maxWidth: 420, overflow: "hidden" }} role="img" aria-label="A cube, three of its edges made long, and lines that meet them">
          {CUBE.map((e, i) => <path key={i} className="g" d={way(e.map(P))} />)}
          {!mode && FAMILY.map((f) => <path key={f} className="f" d={long(onEdges(f).slice(0, 2) as V3[])} />)}
          {EDGES.map((e, i) => <path key={i} className="l" d={long(e)} />)}
          {mode > 0 && <path className="l" strokeDasharray="7 5" d={long([[0, 0, 0], [1, 1, c]])} />}
          {lines.map((f, i) => <path key={i} className="o" d={long(onEdges(f).slice(0, 2) as V3[], 2.6)} />)}
          {missing.map((p, i) => <circle key={i} cx={P(p)[0]} cy={P(p)[1]} r={5} className="b" />)}
          {mode > 0 && ts.map((t) => <circle key={t} cx={P([t, t, c * t])[0]} cy={P([t, t, c * t])[1]} r={5} className="b" />)}
        </svg>
        <div className="duo__say" aria-live="polite">
          {mode ? (
            <>
              <p>The fourth line runs through (0, 0, 0) and (1, 1, <Scrub value={c} min={-4} max={8} label="The height of the second point" show={(v) => (v === 0 ? "½" : `${v < 0 ? "−" : ""}${Math.abs(v)}`)} on={(v) => tilt(v === 0 ? 0.5 : v)} />).</p>
              <p className="big">{["No line", "One line", "Two lines"][ts.length]}</p>
              <p>{ts.length ? `meet${ts.length > 1 ? "" : "s"} all four. The fourth line is hit at the height ${ts.map((t) => dec(c * t)).join(" and ")}.` : "meets all four."}</p>
              <p>For which heights does the number change?</p>
            </>
          ) : (
            <>
              <p>The point ({<Scrub value={k} min={-30} max={40} label="The point on the first edge, in tenths" show={(v) => dec(v / 10, 1)} on={(v) => slide(v === 0 ? 1 : v === 10 ? 11 : v)} />}, 0, 1) on the first edge.</p>
              <p>The other two points are (1, {dec(spots[1][1])}, 0) and (0, 1, {dec(spots[2][2])}).</p>
              <p className="big">One line</p>
              <p>runs through all three. The points 0 and 1 are left out, because one of the other points is at infinity then.</p>
            </>
          )}
          <p>Turn the cube: <Scrub value={turn} min={-180} max={180} step={5} px={5} label="The angle from which one looks" show={(v) => `${v}°`} on={setTurn} /></p>
        </div>
      </div>
    </>
  );
}
