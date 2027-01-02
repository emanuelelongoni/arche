"use client";

import { useState, type CSSProperties } from "react";
import { dec } from "../numbers";
import { Field, view } from "../geo-helly/field";
import { cut, free, hull, lattice, type P } from "./small";
import "../geo-helly/helly.css";
import "./incidence.css";

const FIRST: P[] = [[-3, -2], [2, -3], [3, 1], [-1, 3]];
const v = view(52);
/** An order of the segments that looks random and depends on the number of the cut. */
const mixed = (k: number) => (a: P, b: P) => (k ? Math.abs(Math.sin(12.9898 * (a[0] + 7 * b[0]) + 78.233 * (a[1] + 5 * b[1]) + 2.4 * k)) : Math.hypot(a[0] - b[0], a[1] - b[1]));

/** Four crossings that the reader moves, their hull, and its cuts into empty triangles. */
export default function OwnCuts() {
  const [p, set] = useState(FIRST);
  const [k, again] = useState(1);
  const [first, begin] = useState("");
  const h = hull(p);
  const flat = h.length < 3;
  const { inside, edge } = flat ? { inside: [], edge: [] } : lattice(h);
  const all = [...inside, ...edge];
  const cuts = cut(all, (a, b) => (String([a, b]) === first ? -1 : mixed(k)(a, b)));
  /** Segments that are not in this cut. If the next cut begins with one of them, it is a different one. */
  const now = new Set(cuts.map(String));
  const other = free(all).map(String).filter((e) => !now.has(e));
  const next = () => {
    begin(other[(7 * k) % other.length]);
    again(k + 1);
  };
  const short = () => {
    begin("");
    again(0);
  };
  const [I, B] = [inside.length, edge.length];
  const t = 2 * I + B - 2;
  return (
    <>
      <p>Pull the four corners. The shape is cut into triangles, and each crossing in it is a corner of some of them.</p>
      <div className="duo duo--even">
        <Field v={v} points={p} move={(i, q) => set(p.map((x, j) => (j === i ? q : x)))} says={flat ? "Four crossings on a line" : `${t} triangles`}>
          <path className="body" d={v.d(h)} />
          <path className="edge" d={cuts.map((e) => v.d(e, false)).join("")} />
          {[...inside, ...edge].map((q) => (
            <circle key={String(q)} className="crumb" cx={v.x(q)} cy={v.y(q)} r={4} />
          ))}
        </Field>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as CSSProperties}>
          {flat ? (
            <p className="big">They lie on one line.</p>
          ) : (
            <>
              <p className="big">{t} triangles.</p>
              <p>
                {I} {I === 1 ? "crossing" : "crossings"} inside and {B} on the edge: 2 · {I} + {B} − 2 = {t}.
              </p>
              <p>The area is {dec(t / 2, 1)}.</p>
              {!other.length && <p>This shape has only one cut.</p>}
            </>
          )}
        </div>
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" disabled={!other.length} onClick={next}>
          Cut it in another way
        </button>
        <button type="button" className="drill__link" onClick={short}>
          Take the short cuts first
        </button>
      </p>
    </>
  );
}
