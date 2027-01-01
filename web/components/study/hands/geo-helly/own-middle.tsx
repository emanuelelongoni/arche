"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { Field, view } from "./field";
import { good, worst, type P } from "./small";
import "./helly.css";

const CLOUDS: { name: string; p: P[] }[] = [
  { name: "nine crumbs", p: [[-3.6, -3.2], [2.4, -2.2], [-1.6, 2.8], [-0.6, -0.8], [0.8, 0.2], [-2.2, -0.4], [-1, 0.8], [1.8, 2], [0, -2.3]] },
  { name: "three heaps", p: [[-3.2, -2], [-3, -2.3], [-2.8, -1.9], [3.2, -2.2], [3, -1.8], [2.8, -2.3], [0, 2.7], [0.3, 2.9], [-0.2, 3]] },
  { name: "nearly on a line", p: [[-4, -1.1], [-3, -0.6], [-2, -0.7], [-1, -0.1], [0, 0.1], [1, 0.2], [2, 0.7], [3, 0.6], [4, 1.2]] },
];
const v = view(46);

/** A place among nine crumbs, judged by the worst half-plane that contains it. */
export default function OwnMiddle() {
  const [k, pick] = useState(0);
  const [c, move] = useState<P>([1.5, -1]);
  const [all, show] = useState(false);
  const { p } = CLOUDS[k];
  const { n, u } = worst(c, p);
  const far: P[] = [[c[0] - 30 * u[1], c[1] + 30 * u[0]], [c[0] + 30 * u[1], c[1] - 30 * u[0]], [c[0] + 30 * u[1] + 30 * u[0], c[1] - 30 * u[0] + 30 * u[1]], [c[0] - 30 * u[1] + 30 * u[0], c[1] + 30 * u[0] + 30 * u[1]]];
  // With more decimals than elsewhere, so that no crumb close to the edge is drawn on the wrong side.
  const put = (q: P) => `${v.x(q).toFixed(4)} ${v.y(q).toFixed(4)}`;
  const region = all ? good(p, 3) : [];
  return (
    <>
      <p>Pull the place c. The shaded half-plane contains c and as few of the nine crumbs as possible.</p>
      <Choose names={CLOUDS.map((x) => x.name)} at={k} on={pick} label="The crumbs" />
      <div className="duo duo--even">
        <Field v={v} step={0.1} points={[c]} names="c" kinds={["b"]} move={(_, q) => move(q)} says={`The worst half-plane contains ${n} of the nine crumbs`}>
          <path className="body" d={`M${far.map(put).join("L")}Z`} />
          <path className="rim rim--far" d={`M${put(far[0])}L${put(far[1])}`} />
          {all && <path className="empty" d={region.length ? `M${region.map(put).join("L")}Z` : ""} />}
          {p.map((q, i) => (
            <circle key={i} className="crumb" cx={v.x(q)} cy={v.y(q)} r={6} />
          ))}
        </Field>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as CSSProperties}>
          <p className="big">
            {n} of nine{n >= 3 ? ". This is a good place." : "."}
          </p>
          <p>{n >= 3 ? `Every closed half-plane that contains c has at least ${n} crumbs in it. In a vote no other place gets more than ${9 - n} of the nine votes against c.` : n ? `One can do better: there is a place with at least three.` : "A line separates c from all crumbs."}</p>
          <button type="button" className="drill__link" onClick={() => show(!all)}>
            {all ? "Hide the good places" : "Sketch the region of the good places"}
          </button>
        </div>
      </div>
    </>
  );
}
