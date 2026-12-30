"use client";

import { useMemo, useState } from "react";
import { Choose, Frac } from "../kit";
import { centre, cyclic, lists, permutations, polygon, product, type Table } from "./groups";
import "./nilpotent.css";

const CASES: { name: string; make: () => Table }[] = [
  { name: "Triangle", make: () => polygon(3) },
  { name: "Square", make: () => polygon(4) },
  { name: "Pentagon", make: () => polygon(5) },
  { name: "8 corners", make: () => polygon(8) },
  { name: "A₄", make: () => permutations([[1, 2, 0, 3], [1, 0, 3, 2]]) },
  { name: "Square × C₂", make: () => product(polygon(4), cyclic(2)) },
  { name: "Square × Triangle", make: () => product(polygon(4), polygon(3)) },
  { name: "27 triples modulo 3", make: () => lists(1, 3) },
  { name: "The 32 triples", make: () => lists(2, 2) },
];
const look = (i: number) => {
  const g = CASES[i].make();
  const n = g.names.length;
  const z = new Set(centre(g));
  const with_ = g.mul.map((row, x) => row.map((v, y) => v === g.mul[y][x]));
  const fill = with_.map((r) => r.filter(Boolean).length);
  const row = g.names.map((_, x) => x).sort((x, y) => +z.has(y) - +z.has(x) || fill[y] - fill[x] || x - y);
  return { n, row, with_, d: fill.reduce((s, v) => s + v, 0) };
};

/** The pairs of elements that commute, and the share of them on a line. */
export default function Share() {
  const [c, choose] = useState(0);
  const [seen, note] = useState([0]);
  const { n, row, with_, d } = useMemo(() => look(c), [c]);
  const marks = useMemo(() => seen.map((i) => ({ i, v: ((l) => l.d / l.n ** 2)(look(i)) })), [seen]);
  const u = 240 / n;
  const X = (v: number) => 12 + v * 236;
  return (
    <>
      <Choose names={CASES.map((v) => v.name)} at={c} on={(i) => (choose(i), seen.includes(i) || note([...seen, i]))} label="Which group" />
      <div className="duo">
        <svg viewBox="0 0 240 240" className="art nil__small" role="img" aria-label={`${d} of ${n * n} pairs commute`}>
          <rect width={240} height={240} className="nil__off" />
          {row.flatMap((x, i) => row.map((y, j) => with_[x][y] && <rect key={`${i},${j}`} x={j * u} y={i * u} width={u} height={u} className="nil__pair" />))}
        </svg>
        <div className="duo__say" style={{ "--say": "14em" } as React.CSSProperties}>
          <p>A filled square stands for a pair that commutes. The fullest rows are at the top.</p>
          <p className="big" aria-live="polite">
            {d} of {n * n} pairs: <Frac n={d} d={n * n} />
          </p>
        </div>
      </div>
      <svg viewBox="0 0 260 46" className="art nil__line-of" role="img" aria-label="The shares of the groups that you have chosen, on a line from 0 to 1">
        <path d={`M${X(0)} 18H${X(1)}`} className="nil__axis" />
        {[0, 0.5, 1].map((v) => (
          <g key={v}>
            <path d={`M${X(v)} 13v10`} className="nil__axis" />
            <text x={X(v)} y={41} className="nil__name">
              {v === 0.5 ? "½" : v}
            </text>
          </g>
        ))}
        {marks.map(({ i, v }) => (
          <circle key={i} cx={X(v)} cy={18} r={i === c ? 6 : 4} className={i === c ? "nil__on" : "nil__off"} />
        ))}
      </svg>
    </>
  );
}
