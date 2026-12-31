"use client";

import { useState } from "react";
import { Field } from "../geo-helly/field";
import { clamp, dec } from "../numbers";
import { circumcentre, flat, foot, type T } from "../geo-triangle/plane";
import { seen } from "../geo-triangle/seen";
import "../geo-triangle/triangle.css";
import { add, by, circle, dot, far, sub, trace, type P } from "./round";

const v = seen(40, [2.5, 2.5]);
const T0: T = [[0, 0], [6, 0], [0, 6]];
const SIDES = [[T0[1], T0[2]], [T0[2], T0[0]], [T0[0], T0[1]]] as const;

/** The foot of p on the side line i. On the inclined side it stays in the picture, as the field only bounds p itself. */
const drop = (i: number, p: P): P => {
  const q = foot(p, ...(SIDES[i] as [P, P]));
  if (i > 0) return q;
  const x = clamp(q[0], -1, 7);
  return [x, 6 - x];
};

/** Three marks on the side lines of a triangle, and the three circles. */
export default function OwnMarks() {
  const [m, put] = useState<P[]>([[3, 3], [0, 2], [2, 0]]);
  const rings = T0.map((corner, i): T => [corner, m[(i + 1) % 3], m[(i + 2) % 3]]);
  const ok = rings.every((t) => !flat(t));
  const [o, q] = ok ? rings.map(circumcentre) : [[0, 0] as P, [1, 0] as P];
  // The circles at A and B meet in the mark on AB and in its mirror image in the line of the two centres.
  const f = m[2];
  const same = far(o, q) < 1e-6;
  const w = sub(q, o);
  const common = same ? f : sub(add(by(2, add(o, by(dot(sub(f, o), w) / dot(w, w), w))), [0, 0]), f);
  const out = m.some((p, i) => { const [a, b] = SIDES[i]; const t = dot(sub(p, a), sub(b, a)) / dot(sub(b, a), sub(b, a)); return t < 0 || t > 1; });
  return (
    <div className="duo duo--even">
      <Field v={v} points={m} names="def" step={0.5} digits={2} move={(i, p) => put(m.map((x, j) => (j === i ? drop(i, p) : x)))} says="A triangle with a mark on each side line that can be moved, and three circles">
        {SIDES.map(([a, b], i) => <path key={i} className="hair" d={v.d([add(a, by(3, sub(a, b))), add(b, by(3, sub(b, a)))], false)} />)}
        <path className="tri-side" d={v.d(T0)} />
        {ok && rings.map((t, i) => { const c = circumcentre(t); return <path key={i} className={i === 2 ? "against" : "with"} d={trace(v, circle(c, far(c, t[0])))} />; })}
        {ok && <circle className="tick" cx={v.x(common)} cy={v.y(common)} r={5} />}
      </Field>
      <div className="duo__say" aria-live="polite">
        {ok ? (
          <>
            <p>The three circles meet in the point with the rounded coordinates ({dec(common[0], 2)}, {dec(common[1], 2)}).</p>
            <p>{out ? "A mark lies beyond a corner. The common point is still there." : "All marks lie on the sides."}</p>
            {m.some((p) => far(p, common) < 1e-8) && <p>The common point is one of the marks. For this case the theorem on eight different points says nothing, but the three circles still meet.</p>}
          </>
        ) : <p>A mark lies on a corner. Then two of the three points for a circle are the same, and many circles go through them. Move the mark away from the corner.</p>}
      </div>
    </div>
  );
}
