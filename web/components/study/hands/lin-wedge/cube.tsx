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

/** The heights and the places on the first edge (in tenths) that can be chosen. */
const HEIGHTS = [-4, -3, -2, -1, 0.5, 1, 2, 3, 4, 5, 6, 7, 8];
const PLACES = Array.from({ length: 71 }, (_, i) => i - 30).filter((k) => k !== 0 && k !== 10);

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
  /** The endless line through two points: it goes on far beyond the picture, which cuts it off. */
  const long = ([p, q]: V3[]) => {
    const [[x1, y1], [x2, y2]] = [P(p), P(q)];
    const n = Math.hypot(x2 - x1, y2 - y1);
    if (n < 1e-6) return way([[x1, y1], [x1, y1]]);
    const [dx, dy] = [(x2 - x1) / n, (y2 - y1) / n];
    const t = x1 * dx + y1 * dy, [x, y] = [x1 - t * dx, y1 - t * dy];
    return way([[x - 400 * dx, y - 400 * dy], [x + 400 * dx, y + 400 * dy]]);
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
          {lines.map((f, i) => <path key={i} className="o" d={long(onEdges(f).slice(0, 2) as V3[])} />)}
          {missing.map((p, i) => <circle key={i} cx={P(p)[0]} cy={P(p)[1]} r={5} className="b" />)}
          {mode > 0 && ts.map((t) => <circle key={t} cx={P([t, t, c * t])[0]} cy={P([t, t, c * t])[1]} r={5} className="b" />)}
        </svg>
        <div className="duo__say" aria-live="polite">
          {mode ? (
            <>
              <p>The fourth line runs through (0, 0, 0) and (1, 1, <Scrub value={HEIGHTS.indexOf(c)} min={0} max={HEIGHTS.length - 1} label="The height of the second point" show={(i) => (HEIGHTS[i] === 0.5 ? "½" : `${HEIGHTS[i] < 0 ? "−" : ""}${Math.abs(HEIGHTS[i])}`)} on={(i) => tilt(HEIGHTS[i])} />).</p>
              <p className="big">{["No line", "One line", "Two lines"][ts.length]}</p>
              <p>{ts.length ? `meet${ts.length > 1 ? "" : "s"} all four. The fourth line is hit at the height ${ts.map((t) => dec(c * t)).join(" and ")}.` : "meets all four."}</p>
              <p>The height 0 is left out. There one line meets all four, through (1, 1, 0) and parallel to the first edge. At which other height does the number change?</p>
            </>
          ) : (
            <>
              <p>The point ({<Scrub value={PLACES.indexOf(k)} min={0} max={PLACES.length - 1} label="The point on the first edge" show={(i) => dec(PLACES[i] / 10, 1)} on={(i) => slide(PLACES[i])} />}, 0, 1) on the first edge.</p>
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
