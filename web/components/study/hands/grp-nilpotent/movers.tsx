"use client";

import { useMemo, useState } from "react";
import { Choose } from "../kit";
import { motions, permutations, polygon, quaternions, type Table } from "./groups";
import { at } from "./nilpotent";
import "./nilpotent.css";

const V = ["e", "(1 2)(3 4)", "(1 3)(2 4)", "(1 4)(2 3)"];
/** The matrices with determinant 1 modulo 3, as the units ±1, ±i, ±j, ±k together with a turn of i, j, k. */
const q = quaternions();
const twist = (x: number, k: number) => {
  const [s, l] = [x % 2, x >> 1];
  return l === 0 ? x : (((l - 1 + k) % 3) + 1) * 2 + s;
};
function sixth(): Table {
  const all = [0, 1, 2].flatMap((k) => q.names.map((_, x) => [x, k]));
  const key = new Map(all.map((v, i) => [String(v), i]));
  const mul = all.map(([x, k]) => all.map(([y, l]) => key.get(String([q.mul[x][twist(y, k)], (k + l) % 3]))!));
  return { names: all.map(([x, k]) => q.names[x] + ["", "w", "w²"][k]), mul, inv: mul.map((r) => r.indexOf(0)), e: 0 };
}
const CASES: { name: string; make: () => { g: Table; f: number[] } }[] = [
  { name: "S₄", make: () => ((g) => ({ g, f: V.map((v) => g.names.indexOf(v)) }))(permutations([[1, 0, 2, 3], [1, 2, 3, 0]])) },
  { name: "Hexagon", make: () => ({ g: polygon(6), f: [0, 1, 2, 3, 4, 5] }) },
  { name: "Q₈ ⋊ C₃", make: () => ({ g: sixth(), f: q.names.map((_, i) => i) }) },
  { name: "A₅", make: () => ({ g: permutations([[1, 2, 0, 3, 4], [1, 2, 3, 4, 0]]), f: [0] }) },
];

/** How a group moves its largest nilpotent normal subgroup, and how many elements make the same movement. */
export default function Movers() {
  const [c, choose] = useState(0);
  const [w, turn] = useState(1);
  const { g, f, ways } = useMemo(() => {
    const { g, f } = CASES[c].make();
    return { g, f, ways: motions(g, f) };
  }, [c]);
  const { way, by } = ways[w];
  const [cx, cy, r] = [130, 120, f.length === 4 ? 62 : 88];
  return (
    <>
      <Choose names={CASES.map((v) => v.name)} at={c} on={(i) => (choose(i), turn(i === 3 ? 0 : 1))} label="Which group" />
      <div className="duo">
        <svg viewBox="-20 0 300 240" className="art nil__small" role="img" aria-label={`The ${f.length} elements of F and how they are moved`}>
          <defs>
            <marker id="nil-tip" viewBox="0 0 8 8" refX={7} refY={4} markerWidth={7} markerHeight={7} orient="auto">
              <path d="M0 0 8 4 0 8z" className="nil__tip" />
            </marker>
          </defs>
          {f.length > 1 &&
            way.map((to, i) => {
              if (to === i) return null;
              const [p, s] = [at(i, f.length, r, cx, cy), at(to, f.length, r, cx, cy)];
              const [dx, dy] = [s[0] - p[0], s[1] - p[1]];
              const l = Math.hypot(dx, dy);
              const cut = (t: number, o: number) => `${(t + (o * 17) / l).toFixed(1)}`;
              const m = [(p[0] + s[0]) / 2 + dy * 0.14, (p[1] + s[1]) / 2 - dx * 0.14];
              return <path key={i} d={`M${cut(p[0], dx)} ${cut(p[1], dy)}Q${m[0].toFixed(1)} ${m[1].toFixed(1)} ${cut(s[0], -dx)} ${cut(s[1], -dy)}`} className="nil__arrow" markerEnd="url(#nil-tip)" />;
            })}
          {f.map((x, i) => {
            const [px, py] = f.length === 1 ? [cx, cy] : at(i, f.length, r, cx, cy);
            const [tx, ty] = f.length === 1 ? [cx, cy - 22] : at(i, f.length, r + 20, cx, cy);
            const side = Math.abs(tx - cx) < 20 ? "middle" : tx > cx ? "start" : "end";
            return (
              <g key={x}>
                <circle cx={px} cy={py} r={9} className={way[i] === i ? "nil__on" : "nil__off"} />
                <text x={tx} y={ty + 5} className="nil__name" style={{ textAnchor: f.length === 1 ? "middle" : side }}>
                  {g.names[x]}
                </text>
              </g>
            );
          })}
        </svg>
        <div className="duo__say" style={{ "--say": "15em" } as React.CSSProperties}>
          <p>
            All {g.names.length} elements of <i>G</i>. Those in one box move <i>F</i> in the same way.
          </p>
          <div className="nil__boxes" role="group" aria-label="Ways to move F">
            {ways.map((v, i) => (
              <button key={i} type="button" aria-pressed={i === w} aria-label={`Way ${i + 1}, made by ${v.by.length} elements, among them ${g.names[v.by[0]]}`} onClick={() => turn(i)}>
                {v.by.map((b) => (
                  <i key={b} />
                ))}
              </button>
            ))}
          </div>
          <p aria-live="polite">
            {ways.length === 1 ? "There is one way" : `There are ${ways.length} ways`}, and {by.length} elements for each. The box you chose: {by.slice(0, 4).map((b) => g.names[b]).join(", ")}
            {by.length > 4 && ", …"}
          </p>
        </div>
      </div>
    </>
  );
}
