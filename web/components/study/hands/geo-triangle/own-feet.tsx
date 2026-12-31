"use client";

import { useState } from "react";
import { Field } from "../geo-helly/field";
import { Choose } from "../kit";
import { clamp, dec } from "../numbers";
import "../geo-helly/helly.css";
import "../geo-conics/conics.css";
import "./triangle.css";

import { area, circumcentre, far, foot, len, sides, sub, type P, type T } from "./plane";
import { seen } from "./seen";

const v = seen(42, [0, 0]);
/** P stays in this frame, so that its three feet stay in the picture for both triangles. */
const [WIDE, HIGH] = [3.25, 3];
const s3 = Math.sqrt(3);
const TRIANGLES: [string, T][] = [["equilateral", [[0, 2.5], [-1.25 * s3, -1.25], [1.25 * s3, -1.25]]], ["crooked", [[-0.7, 2.4], [-2.4, -0.7], [2, -1.5]]]];

/** The feet of the perpendiculars from a point to the three side lines. */
export default function OwnFeet() {
  const [k, choose] = useState(0);
  const [p, put] = useState<P>([1, 0.5]);
  const t = TRIANGLES[k][1];
  const o = circumcentre(t);
  const R = far(o, t[0]);
  const feet = [foot(p, t[1], t[2]), foot(p, t[2], t[0]), foot(p, t[0], t[1])] as const;
  const d = t.map((q) => far(p, q));
  const e = sides(feet);
  const l = sides(t);
  const off = far(o, p) - R;
  const F = area(feet);
  const near = Math.abs(off) < 0.06;
  const on = Math.abs(off) < 1e-9;
  const words = k ? sides(t).map((x, i) => x * d[i]) : d;
  const top = Math.max(...words);
  const rest = words[0] + words[1] + words[2] - top;
  const move = (q: P) => {
    const to: P = [clamp(q[0], -WIDE, WIDE), clamp(q[1], -HIGH, HIGH)];
    if (to[0] !== p[0] || to[1] !== p[1]) put(to);
  };
  return (
    <>
      <Choose names={TRIANGLES.map((x) => x[0])} at={k} on={choose} label="The triangle" />
      <div className="duo duo--even">
        <Field v={v} points={[p]} names="P" step={0.25} move={(_, q) => move(q)} says="A triangle, a point that can be moved, and the triangle of its three feet">
          <path className="hair hair--dash" style={{ opacity: 0.4 }} d={v.d([[-WIDE, -HIGH], [WIDE, -HIGH], [WIDE, HIGH], [-WIDE, HIGH]])} />
          <circle className="hair" cx={v.x(o)} cy={v.y(o)} r={R * v.s} />
          <path className="tri-side" d={v.d(t)} />
          {feet.map((q, i) => { const [x, y] = [t[(i + 1) % 3], t[(i + 2) % 3]]; return <g key={i}><path className="hair hair--dash" d={v.d([p, q], false)} /><path className="hair hair--dash" d={v.d([far(q, x) < far(q, y) ? x : y, q], false)} /></g>; })}
          <path className={off > 0 ? "against" : "with"} d={v.d(feet)} />
          {t.map((q, i) => { const u = sub(q, o); return <text key={i} className="mark" x={v.x([q[0] + (0.3 * u[0]) / len(u), q[1] + (0.3 * u[1]) / len(u)])} y={v.y([q[0] + (0.3 * u[0]) / len(u), q[1] + (0.3 * u[1]) / len(u)]) + 5}>{"ABC"[i]}</text>; })}
        </Field>
        <div className="duo__say" aria-live="polite">
          <p>{on ? "P is on the circle. The three feet are on one line." : near ? "P is close to the circle. The three feet are nearly on one line." : off < 0 ? "P is inside the circle. The triangle of the feet runs around like ABC." : "P is outside the circle. The triangle of the feet runs the other way round."}</p>
          <p>{k ? "The products of a side and the distance from the opposite corner are" : "The sticks |PA|, |PB|, |PC| have the lengths"} {words.map((x) => dec(x, 2)).join(", ")}. {on ? "The largest is exactly the sum of the two others." : dec(top, 2) === dec(rest, 2) ? "The largest is a little smaller than the sum of the two others. The rounded numbers do not show this." : `The largest is ${dec(top, 2)}, and the two others together are ${dec(rest, 2)}.`}</p>
          <p>The triangle of the feet has the sides {e.map((x) => dec(x, 2)).join(", ")}. Each is {k ? "such a product" : "a stick"} times {dec(k ? 1 / (2 * R) : l[0] / (2 * R), 3)}.</p>
          <p>Its area is {dec(Math.abs(F), 2)}. ABC has the area {dec(area(t), 2)}. All numbers are rounded.</p>
          <p>P can be pulled anywhere in the dashed frame.</p>
        </div>
      </div>
    </>
  );
}
