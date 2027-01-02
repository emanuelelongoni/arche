"use client";

import { useMemo, useState } from "react";
import { Choose } from "../kit";
import { commutator, permutations, polygon, run, type Table } from "./groups";
import { at } from "./nilpotent";
import "./nilpotent.css";

const CASES: { name: string; make: () => Table; xs: number[] }[] = [
  { name: "S₃", make: () => polygon(3), xs: [0, 1, 2, 3, 4, 5] },
  { name: "Square", make: () => polygon(4), xs: [0, 1, 2, 4, 5] },
  { name: "Pentagon", make: () => polygon(5), xs: [0, 1, 2, 5] },
  { name: "8 corners", make: () => polygon(8), xs: [0, 1, 2, 4, 8, 9] },
  { name: "A₄", make: () => permutations([[1, 2, 0, 3], [1, 0, 3, 2]]), xs: [] },
];

/** y → [y, x] again and again, drawn as arrows between the elements of a small group. */
export default function Machine() {
  const [c, choose] = useState(0);
  const g = useMemo(() => CASES[c].make(), [c]);
  const xs = CASES[c].xs.length ? CASES[c].xs : [g.e, g.names.indexOf("(1 2)(3 4)"), g.names.indexOf("(1 2 3)")];
  const [k, take] = useState(0);
  const [y, start] = useState(1);
  const x = xs[k];
  const list = run(g, x, y);
  const n = g.names.length;
  const R = 112;
  const spot = (i: number, r = R) => at(i, n, r, 160, 150);
  const ends = list[list.length - 1] === g.e;
  const used = new Set(list.slice(0, -1));
  return (
    <>
      <Choose names={CASES.map((v) => v.name)} at={c} on={(i) => (choose(i), take(0), start(1))} label="Which group" />
      <div className="nil__pick">
        <span>
          <i>x</i> =
        </span>
        <Choose names={xs.map((i) => g.names[i])} at={k} on={take} label="The element x" />
      </div>
      <div className="duo">
        <svg viewBox="0 0 320 300" className="art nil__wide" role="group" aria-label={`The ${n} elements. Choose y.`}>
          <defs>
            <marker id="nil-run" viewBox="0 0 8 8" refX={7} refY={4} markerWidth={6} markerHeight={6} orient="auto">
              <path d="M0 0 8 4 0 8z" className="nil__tip" />
            </marker>
            <marker id="nil-rest" viewBox="0 0 8 8" refX={7} refY={4} markerWidth={6} markerHeight={6} orient="auto">
              <path d="M0 0 8 4 0 8z" className="nil__tip--rest" />
            </marker>
          </defs>
          {g.names.map((_, i) => {
            const to = commutator(g, i, x);
            const on = used.has(i);
            const [px, py] = spot(i);
            if (to === i) return i === g.e ? null : <circle key={i} cx={spot(i, R - 20)[0]} cy={spot(i, R - 20)[1]} r={12} className={on ? "nil__arrow" : "nil__arrow nil__arrow--rest"} />;
            const [qx, qy] = spot(to);
            const [dx, dy] = [qx - px, qy - py];
            const l = Math.hypot(dx, dy);
            const s = 14 / l;
            const m = [(px + qx) / 2 + dy * 0.12, (py + qy) / 2 - dx * 0.12];
            return <path key={i} d={`M${(px + dx * s).toFixed(1)} ${(py + dy * s).toFixed(1)}Q${m[0].toFixed(1)} ${m[1].toFixed(1)} ${(qx - dx * s).toFixed(1)} ${(qy - dy * s).toFixed(1)}`} className={on ? "nil__arrow" : "nil__arrow nil__arrow--rest"} markerEnd={`url(#${on ? "nil-run" : "nil-rest"})`} />;
          })}
          {g.names.map((name, i) => {
            const [px, py] = spot(i);
            const [tx, ty] = spot(i, R + 24);
            return (
              <g key={i} role="button" tabIndex={0} aria-pressed={i === y} aria-label={`y = ${name}`} className="nil__key" onClick={() => start(i)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), start(i))}>
                <circle cx={px} cy={py} r={20} className="hit" />
                <circle cx={px} cy={py} r={8} className={i === y ? "nil__on" : i === g.e ? "nil__end" : "nil__off"} />
                <text x={tx} y={ty + 5} className="nil__name">
                  {name}
                </text>
              </g>
            );
          })}
        </svg>
        <div className="duo__say" style={{ "--say": "13em" } as React.CSSProperties}>
          <p>
            Choose <i>y</i> in the drawing. Each arrow leads from an element <i>y</i> to [<i>y</i>, <i>x</i>].
          </p>
          <p className="big" aria-live="polite">
            {list.map((i) => g.names[i]).join(" → ")}
            {!ends && " → …"}
          </p>
          <p>{ends ? (list.length === 1 ? "It has stopped before the first round." : `It stops after ${list.length - 1} ${list.length === 2 ? "round" : "rounds"}.`) : "An element has come back. So this goes on for ever."}</p>
        </div>
      </div>
    </>
  );
}
