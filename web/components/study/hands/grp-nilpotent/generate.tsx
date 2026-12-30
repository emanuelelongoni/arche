"use client";

import { useMemo, useState, type MouseEvent } from "react";
import { Choose, Frac, Scrub, place } from "../kit";
import { cyclic, made, permutations, polygon, quaternions, type Table } from "./groups";
import "./nilpotent.css";

const CASES: { name: string; make: () => Table }[] = [
  { name: "Square", make: () => polygon(4) },
  { name: "8 corners", make: () => polygon(8) },
  { name: "16 corners", make: () => polygon(16) },
  { name: "Quaternions", make: quaternions },
  { name: "Triangle", make: () => polygon(3) },
  { name: "ℤ/12", make: () => cyclic(12) },
  { name: "S₄", make: () => permutations([[1, 0, 2, 3], [1, 2, 3, 0]]) },
];

/** All pairs of elements of a group, coloured if they generate it. */
export default function Generate() {
  const [c, choose] = useState(0);
  const [at, go] = useState([1, 4]);
  const { g, full } = useMemo(() => {
    const g = CASES[c].make();
    return { g, full: g.names.map((_, x) => g.names.map((_, y) => made(g, [x, y]).size === g.names.length)) };
  }, [c]);
  const n = g.names.length;
  // elements that generate with the same partners stand side by side
  const row = useMemo(() => {
    const kinds = full.map((r) => r.map(Number).join(""));
    const first = [...new Set(kinds)];
    return g.names.map((_, i) => i).sort((i, j) => first.indexOf(kinds[i]) - first.indexOf(kinds[j]) || i - j);
  }, [g, full]);
  const u = 240 / n;
  const [x, y] = at.map((i) => row[Math.min(i, n - 1)]);
  const good = full.reduce((s, r) => s + r.filter(Boolean).length, 0);
  const size = made(g, [x, y]).size;
  const pick = (e: MouseEvent<SVGSVGElement>) => {
    const p = place(e.currentTarget, e);
    const to = (v: number) => Math.max(0, Math.min(n - 1, Math.floor(v / u)));
    go([to(p.y), to(p.x)]);
  };
  return (
    <>
      <Choose names={CASES.map((v) => v.name)} at={c} on={(i) => (choose(i), go([1, 4]))} label="Which group" />
      <div className="duo">
        <svg viewBox="0 0 240 240" className="art nil__small" role="img" aria-label={`The ${n * n} pairs, ${good} of them coloured`} onClick={pick}>
          <rect width={240} height={240} className="nil__off" />
          {row.flatMap((i, r) => row.map((j, s) => full[i][j] && <rect key={`${r},${s}`} x={s * u} y={r * u} width={u} height={u} className="nil__pair" />))}
          <rect x={Math.min(at[1], n - 1) * u} y={Math.min(at[0], n - 1) * u} width={u} height={u} className="nil__frame" />
        </svg>
        <div className="duo__say" style={{ "--say": "14em" } as React.CSSProperties}>
          <p>
            <Scrub value={Math.min(at[0], n - 1)} min={0} max={n - 1} label="The first element" show={(v) => g.names[row[v]]} on={(v) => go([v, at[1]])} /> and{" "}
            <Scrub value={Math.min(at[1], n - 1)} min={0} max={n - 1} label="The second element" show={(v) => g.names[row[v]]} on={(v) => go([at[0], v])} /> generate {size === n ? "the whole group" : `${size} of the ${n} elements`}.
          </p>
          <p className="big" aria-live="polite">
            {good} of {n * n} pairs: <Frac n={good} d={n * n} />
          </p>
        </div>
      </div>
    </>
  );
}
