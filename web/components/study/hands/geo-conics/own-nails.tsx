"use client";

import { useState } from "react";
import { Field, view } from "../geo-helly/field";
import "../geo-helly/helly.css";
import "./conics.css";
import { mixed, pieces, type P } from "./table";

const v = view(32);
const NAILS: P[] = [[4, 0], [-4, 0], [0, 3], [0, -3]];

/** Four nails that stay and a fifth one that the reader moves. */
export default function OwnNails() {
  const [five, move] = useState<P[]>([[3, 1]]);
  const [p] = five;
  const lam = mixed(p);
  const old = NAILS.some((n) => n[0] === p[0] && n[1] === p[1]);
  const flat = lam !== null && Math.abs(Math.abs(lam) - 1 / 6) < 1e-9;
  const kind = old ? "Too few nails." : lam === null ? "Two lines." : flat ? "Two parallel lines." : Math.abs(lam) < 1 / 6 ? "An ellipse." : "A hyperbola.";
  return (
    <div className="duo duo--even">
      <Field v={v} points={five} move={(_, q) => move([q])} names="E" step={0.5} kinds={["b"]} says="Four fixed nails and a fifth one that you can move">
        {!old && lam === null && <path className="track" d={v.line([1, 0], 0) + v.line([0, 1], 0)} />}
        {lam !== null && pieces(lam, 8, 7).map((c, i) => <path key={i} className="track" d={v.d(c, false)} />)}
        {NAILS.map((n) => (
          <circle key={String(n)} className="crumb" cx={v.x(n)} cy={v.y(n)} r={6} />
        ))}
      </Field>
      <div className="duo__say" aria-live="polite">
        <p className="big">{kind}</p>
        <p>
          {old
            ? "The fifth nail is in the same place as one of the others. Infinitely many conics pass through the four."
            : lam === null
              ? "The fifth nail is on a line with two of the others. The conic is the pair of the axes."
              : "This is the only curve of degree two through the five nails."}
        </p>
        <p>Move the fifth nail.</p>
      </div>
    </div>
  );
}
