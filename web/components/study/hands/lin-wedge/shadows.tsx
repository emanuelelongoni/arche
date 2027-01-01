"use client";

import { useState } from "react";
import { Scrub, signed } from "../kit";
import { iso, way, wedge, type V3 } from "./wedge";
import "./wedge.css";

/** A parallelogram in a corner of a room, and its shadows on the floor and the two walls. */
export default function Shadows() {
  const [v, setV] = useState<V3>([1, 2, 0]);
  const [w, setW] = useState<V3>([0, 1, 2]);
  const p = wedge(v, w);
  const sum = p.reduce((s, q) => s + q * q, 0);
  const back = -3.4;
  const corners: V3[] = [[0, 0, 0], v, [v[0] + w[0], v[1] + w[1], v[2] + w[2]], w];
  const mid = [0, 1, 2].map((i) => corners[2][i] / 2);
  const draw = (f: (c: number[]) => number[]) => way(corners.map((c) => { const [x, y, z] = f(c.map((n, i) => n - mid[i])); return iso(x, y, z, 17); }), true);
  const edge = (a: number[], b: number[]) => way([iso(a[0], a[1], a[2], 17), iso(b[0], b[1], b[2], 17)]);
  const triple = (u: V3, on: (u: V3) => void, name: string) => (
    <div>
      <i>{name}</i> = (
      {u.map((n, i) => (
        <span key={i}>{i > 0 && ", "}<Scrub value={n} min={-3} max={3} label={`Coordinate ${i + 1} of ${name}`} on={(m) => on(u.map((o, j) => (j === i ? m : o)) as V3)} /></span>
      ))}
      )
    </div>
  );
  const f = 3.4;
  return (
    <>
      <div className="lw-row">{triple(v, setV, "v")}{triple(w, setW, "w")}</div>
      <div className="duo">
        <svg viewBox="-112 -104 224 212" className="lw" style={{ maxWidth: 400 }} role="img" aria-label={`A parallelogram with shadows of area ${p.map(Math.abs).join(", ")}`}>
          <path className="g" d={edge([back, back, back], [f, back, back])} />
          <path className="g" d={edge([back, back, back], [back, f, back])} />
          <path className="g" d={edge([back, back, back], [back, back, 2.2])} />
          <path className="shade" d={draw(([x, y]) => [x, y, back])} />
          <path className="shade" d={draw(([x, , z]) => [x, back, z])} />
          <path className="shade" d={draw(([, y, z]) => [back, y, z])} />
          <path className="sheet" d={draw((c) => c)} />
        </svg>
        <div className="duo__say" aria-live="polite">
          <p><i>p</i><sub>12</sub> = {signed(p[0])} on the floor, <i>p</i><sub>13</sub> = {signed(p[1])} and <i>p</i><sub>23</sub> = {signed(p[2])} on the walls.</p>
          <p>The squares have the sum {sum}.</p>
          <p className="big">Area {Number.isInteger(Math.sqrt(sum)) ? Math.sqrt(sum) : `√${sum}`}</p>
          <p>{sum === 0 ? "The two vectors lie on one line." : "Can you find another pair with the same three shadows? And one with the area 3?"}</p>
        </div>
      </div>
    </>
  );
}
