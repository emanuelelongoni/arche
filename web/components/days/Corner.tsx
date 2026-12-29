"use client";

import { useState } from "react";
import { angle, cornerOf, SHAPES, type Sides } from "../../lib/days/corner";

const R = 74;
/** A regular polygon with one corner in the middle and one side in the direction `from`, in degrees. */
function polygon(sides: number, from: number) {
  let [x, y, a] = [0, 0, from];
  const points: string[] = [];
  const side = sides === 6 ? R * 0.62 : sides === 5 ? R * 0.74 : R;
  for (let i = 0; i < sides; i++) {
    points.push(`${x.toFixed(2)},${y.toFixed(2)}`);
    x += side * Math.cos((a * Math.PI) / 180);
    y += side * Math.sin((a * Math.PI) / 180);
    a += 360 / sides;
  }
  return points.join(" ");
}

/** Cards of one kind around a corner: is there a gap, and what does it say? */
export function Corner() {
  const [sides, shape] = useState<Sides>(4);
  const [many, count] = useState(3);
  const c = cornerOf(sides, many);
  return (
    <figure className="tryit corner">
      <div className="corner__pick" role="group" aria-label="Kind of card">
        {(Object.keys(SHAPES).map(Number) as Sides[]).map((s) => (
          <button key={s} type="button" aria-pressed={s === sides} onClick={() => shape(s)}>
            {SHAPES[s]}
          </button>
        ))}
      </div>
      <div className="corner__pick" role="group" aria-label="How many at a corner">
        {[3, 4, 5, 6].map((n) => (
          <button key={n} type="button" aria-pressed={n === many} onClick={() => count(n)}>
            {n}
          </button>
        ))}
      </div>
      <svg viewBox="-125 -125 250 250" aria-hidden="true">
        {Array.from({ length: many }, (_, i) => (
          <polygon key={i} points={polygon(sides, i * angle(sides) - 90 + c.gap / 2)} />
        ))}
      </svg>
      <p role="status">
        {c.gap > 0 ? (
          <>
            The gap is {c.gap}°, and 720 ÷ {c.gap} = {c.corners}. If every corner is like this one, the solid has {c.corners} corners and {c.faces} faces: {c.name}.
          </>
        ) : c.gap === 0 ? (
          <>No gap. The cards lie flat, and one can tile a whole floor in this way, but build no corner of a solid.</>
        ) : (
          <>{-c.gap}° too much: in the drawing, cards lie on top of each other. They must go up and down like a saddle. With every corner like this one they never close to a ball.</>
        )}
      </p>
    </figure>
  );
}
