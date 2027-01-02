"use client";

import { useMemo, useState } from "react";
import { Choose } from "../kit";
import { divisors, touch, values, type Term } from "./values";
import "./renaming.css";

const FROM: [string, number, Term[]][] = [
  ["Two pairs", 5, [[0, 1, 1], [2, 3, 1]]],
  ["All round", 5, [[0, 1, 1], [1, 2, 1], [2, 3, 1], [3, 4, 1], [4, 0, 1]]],
  ["One arrow", 5, [[0, 1, 2]]],
  ["Four unknowns", 4, [[0, 1, 1], [2, 3, 1]]],
];
const SUB = "₁₂₃₄₅";
const at = (i: number, n: number, r: number) => {
  const a = (2 * Math.PI * i) / n + (n === 4 ? -Math.PI / 4 : 0);
  return [Math.round(r * Math.sin(a) * 100) / 100, Math.round(-r * Math.cos(a) * 100) / 100];
};

function Lines({ f, n, r, cut }: { f: Term[]; n: number; r: number; cut: number }) {
  return f.map(([a, b, k]) => {
    const [[x, y], [u, v]] = [at(a, n, r), at(b, n, r)];
    const l = Math.hypot(u - x, v - y);
    const [dx, dy] = [(u - x) / l, (v - y) / l];
    const [ex, ey] = [u - dx * cut, v - dy * cut];
    const h = r > 40 ? 11 : 6;
    return (
      <g key={`${a}${b}`}>
        <line x1={x} y1={y} x2={ex} y2={ey} className="arc" />
        {k === 2 && <path d={`M${ex} ${ey}L${ex - h * dx - (h / 2) * dy} ${ey - h * dy + (h / 2) * dx}L${ex - h * dx + (h / 2) * dy} ${ey - h * dy - (h / 2) * dx}Z`} className="tip" />}
      </g>
    );
  });
}

/** The reader draws a formula in four or five unknowns; the page writes it in all orders and marks the number of values among the divisors. */
export default function Formula() {
  const [n, size] = useState(5);
  const [f, set] = useState<Term[]>(FROM[0][2]);
  const [held, hold] = useState<number | null>(null);
  const [found, find] = useState<Record<number, number[]>>({ 4: [], 5: [15] });
  const all = useMemo(() => values(f, n), [f, n]);
  const change = (g: Term[], m = n) => {
    size(m);
    set(g);
    hold(null);
    const c = values(g, m).length;
    find((old) => (old[m].includes(c) ? old : { ...old, [m]: [...old[m], c] }));
  };
  const pick = (i: number) => {
    if (held === null) hold(i);
    else if (held === i) hold(null);
    else change(touch(f, held, i));
  };
  const total = n === 5 ? 120 : 24;
  const c = all.length;
  return (
    <>
      <Choose names={FROM.map((x) => x[0])} at={FROM.findIndex((x) => x[1] === n && JSON.stringify(x[2]) === JSON.stringify(f))} on={(i) => change(FROM[i][2], FROM[i][1])} label="Begin with" />
      <div className="duo">
        <div>
          <svg viewBox="-150 -125 300 250" className="art renames formula" role="group" aria-label={`${n} unknowns; touch two of them to change the formula`}>
            <Lines f={f} n={n} r={84} cut={17} />
            {Array.from({ length: n }, (_, i) => {
              const [x, y] = at(i, n, 84);
              const [u, v] = at(i, n, 112);
              return (
                <g key={i} className="pick" role="button" tabIndex={0} aria-pressed={held === i} aria-label={`Unknown ${i + 1}`} onClick={() => pick(i)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), pick(i))}>
                  <circle cx={x} cy={y} r={30} fill="transparent" className="hit" />
                  <circle cx={x} cy={y} r={12} className="place place--left" />
                  {held === i && <circle cx={x} cy={y} r={18} className="picked" />}
                  <text x={u} y={v + 6}>
                    {i + 1}
                  </text>
                </g>
              );
            })}
          </svg>
          <p>Touch two points. If neither a line nor an arrow joins them, their product is added. If there is a line, it becomes an arrow to the point that you touched second, and this unknown is squared. If there is an arrow, the term goes away.</p>
        </div>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
            <p className="formula__f">{f.length ? f.map(([a, b, k]) => `x${SUB[a]}x${SUB[b]}${k === 2 ? "²" : ""}`).join(" + ") : "0"}</p>
            <p>
              <b>
                {c} {c === 1 ? "value" : "values"}
              </b>
              . {total / c === 1 ? "Only e leaves" : `${total / c} of the ${total} permutations leave`} the formula alone.
            </p>
          </div>
          <div className="formula__all" role="img" aria-label={`${Math.min(c, 15)} of the ${c} values, drawn`}>
            {all.slice(0, 15).map((g, i) => (
              <svg key={i} viewBox="-24 -24 48 48" className="renames" aria-hidden="true">
                <Lines f={g} n={n} r={17} cut={3} />
                {Array.from({ length: n }, (_, j) => (
                  <circle key={j} cx={at(j, n, 17)[0]} cy={at(j, n, 17)[1]} r={2.6} className="place place--left" />
                ))}
              </svg>
            ))}
          </div>
          <p>{c > 15 ? `These are 15 of them.` : "These are all of them."} The divisors of {total}, with those you have met:</p>
          <p className="formula__row">
            {divisors(total).map((d) => (
              <span key={d} data-now={d === c || undefined} data-met={found[n].includes(d) || undefined}>
                {d}
              </span>
            ))}
          </p>
        </div>
      </div>
    </>
  );
}
