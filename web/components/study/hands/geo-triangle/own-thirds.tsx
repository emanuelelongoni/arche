"use client";

import { useState } from "react";
import { Field } from "../geo-helly/field";
import { dec } from "../numbers";
import "../geo-helly/helly.css";
import "../geo-conics/conics.css";
import "./triangle.css";

import { area, len, sides, sub, thirds, dot, type P, type T } from "./plane";
import { seen } from "./seen";

const v = seen(44, [0, 0]);
/** An angle with one decimal, and a small one not as 0. */
const shown = (x: number) => (x < 0.05 ? "less than 0.05°" : `${dec(x, 1)}°`);

/** The rays that divide the angles of the reader's triangle into thirds. */
export default function OwnThirds() {
  const [ps, put] = useState<P[]>([[-1, 3], [-4, -2.5], [4, -3]]);
  const t = ps as unknown as T;
  const flat = Math.abs(area(t)) < 1e-9;
  const m = flat ? null : thirds(t);
  const angle = (i: number) => { const [x, y] = [sub(t[(i + 1) % 3], t[i]), sub(t[(i + 2) % 3], t[i])]; return (Math.acos(dot(x, y) / len(x) / len(y)) * 180) / Math.PI; };
  return (
    <div className="duo duo--even">
      <Field v={v} points={ps} names="abc" step={0.25} move={(i, p) => put(ps.map((x, j) => (j === i ? p : x)))} says="A triangle whose corners can be moved, with the rays that divide its angles into three equal parts">
        <path className="body" d={v.d(ps)} />
        {m && [0, 1, 2].map((i) => <g key={i}><path className="hair" d={v.d([t[i], m[i], t[(i + 1) % 3]], false)} /></g>)}
        {m && <path className="with" d={v.d(m)} />}
        {m && m.map((p, i) => <circle key={i} className="spot" cx={v.x(p)} cy={v.y(p)} r={3.5} />)}
      </Field>
      <div className="duo__say" aria-live="polite">
        {m ? (
          <>
            <p>The angles are, rounded, {[0, 1, 2].map((i) => shown(angle(i))).join(", ")}.</p>
            <p>The three distances between the points inside are, rounded, {sides(m).map((x) => dec(x, 4)).join(", ")}.</p>
            <p>Move the corners. What changes, and what does not?</p>
          </>
        ) : (
          <p>The three corners are on one line, so they do not form a triangle. Move the corners to three different places that are not on one line, and the rays appear.</p>
        )}
      </div>
    </div>
  );
}
