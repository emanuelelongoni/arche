"use client";

import { useState } from "react";
import { Field } from "../geo-helly/field";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { circumcentre, dot, falseProof, far, flat, sub, type P } from "./plane";
import { seen } from "./seen";
import "../geo-helly/helly.css";
import "../geo-conics/conics.css";
import "./triangle.css";

const v = seen(44, [2.5, 2]);
const FIRST: [string, P[]][] = [["3, 4, 5", [[0, 0], [4, 0], [0, 3]]], ["almost equal", [[2, 5], [0, 0], [5, 0]]], ["two equal sides", [[2, 5], [0, 0], [4, 0]]], ["crooked", [[0, 0], [6, 0], [1, 2]]]];

/** The false proof that every triangle has two equal sides, on the reader's own triangle. */
export default function OwnDrawing() {
  const [k, choose] = useState(0);
  const [ps, put] = useState<P[]>(FIRST[0][1]);
  const [ring, see] = useState(false);
  const [a, b, c] = ps;
  const t = [a, b, c] as const;
  const f = falseProof(t);
  const [r, s] = [far(a, b), far(a, c)];
  const inside = (x: P, end: P) => dot(sub(x, a), sub(end, a)) <= dot(sub(end, a), sub(end, a)) + 1e-9;
  const none = flat(t);
  const line = (name: string, foot: string, corner: string, whole: number, x: P, end: P) => {
    const [p, q] = [far(a, x), far(x, end)];
    const on = inside(x, end);
    const exact = [p, q, whole].every((n) => Math.abs(n * 100 - Math.round(n * 100)) < 1e-6);
    const sign = on ? "+" : "−";
    return (
      <p>
        {name} = A{foot} {sign} {foot}{corner}{exact ? ` = ${dec(p, 2)} ${sign} ${dec(q, 2)} = ${dec(whole, 2)}` : `, about ${dec(whole, 2)}`}, since {foot} is {on ? `between A and ${corner}` : `beyond ${corner}`}.
      </p>
    );
  };
  const says = none
    ? "The three points are on one line. This is no triangle."
    : !f
      ? "Here AB and AC are equal. The bisecting ray from A lies on the line that is perpendicular to BC in its middle. So there is no single point K, and the proof has nothing to do."
      : "AE and AF are equal, and EB and FC are equal.";
  const o = none ? null : circumcentre(t);
  const wide = o !== null && far(o, a) >= 60;
  return (
    <>
      <Choose names={FIRST.map((x) => x[0])} at={k} on={(i) => { choose(i); put(FIRST[i][1]); }} label="A triangle to begin with" />
      <div className="duo duo--even">
        <Field v={v} points={ps} names="ABC" step={0.5} move={(i, p) => { choose(-1); put(ps.map((q, j) => (j === i ? p : q))); }} says="A triangle whose corners can be moved">
          <path className="body" d={v.d(ps)} />
          {ring && o && !wide && <circle className="hair hair--dash" cx={v.x(o)} cy={v.y(o)} r={far(o, a) * v.s} />}
          {f && (
            <>
              <path className="hair" d={v.d([a, f.K], false)} />
              <path className="hair hair--dash" d={v.d([a, f.E], false)} />
              <path className="hair hair--dash" d={v.d([a, f.F], false)} />
              <path className="with" d={v.d([f.E, f.K, f.F], false)} />
              <path className="against" d={v.d([b, f.K, c], false)} />
              {([["K", f.K], ["E", f.E], ["F", f.F]] as [string, P][]).map(([n, p]) => (
                <g key={n}>
                  <circle className="spot" cx={v.x(p)} cy={v.y(p)} r={4.5} />
                  <text className="mark" x={v.x(p) + 8} y={v.y(p) + 18}>{n}</text>
                </g>
              ))}
            </>
          )}
          <path className="tri-side" d={v.d(ps)} />
        </Field>
        <div className="duo__say" aria-live="polite">
          <p>{says}</p>
          {f && line("AB", "E", "B", r, f.E, b)}
          {f && line("AC", "F", "C", s, f.F, c)}
          <div className="lamps"><label>
            <input type="checkbox" checked={ring} onChange={(e) => see(e.target.checked)} />{" "}Show the circle through A, B, C
          </label></div>
          {ring && wide && <p>There is such a circle, but it is too large for this drawing.</p>}
          {ring && none && <p>There is no single circle to show for three points on one line.</p>}
        </div>
      </div>
    </>
  );
}
