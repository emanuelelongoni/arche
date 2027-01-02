"use client";

import { useMemo, useState, type CSSProperties } from "react";
import { Choose, Scrub, signed } from "../kit";
import { group, steps, type Matrix } from "./smith";
import "./grp-abelian.css";

const GIVEN: { name: string; m: Matrix }[] = [
  { name: "4 and 6", m: [[4, 0], [0, 6]] },
  { name: "a remainder", m: [[4, 10, 2], [6, 9, 3], [8, 2, 6]] },
  { name: "three generators", m: [[2, 4, 4], [6, 6, 12]] },
];

/** A matrix of the reader's choice, taken to its diagonal form step by step. */
export default function Reduce() {
  const [m, set] = useState(GIVEN[0].m);
  const [k, go] = useState(0);
  const all = useMemo(() => steps(m), [m]);
  const at = Math.min(k, all.length - 1);
  const { m: now, say, at: mark } = all[at];
  const { orders, free } = group(m);
  const end = at === all.length - 1;
  const own = (n: Matrix) => {
    set(n);
    go(0);
  };
  return (
    <>
      <div className="hands__acts">
        <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String(g.m) === String(m))} on={(i) => own(GIVEN[i].m)} label="Matrices to begin with" />
      </div>
      <div className="duo">
        <div>
          <div className="ab-matrix" style={{ "--n": m[0].length } as CSSProperties} role="group" aria-label={at ? `Rows ${now.map((r) => r.map(signed).join(", ")).join("; ")}` : "The matrix, with entries that you can change"}>
            {now.flatMap((r, i) =>
              r.map((v, j) => (
                <span key={`${i},${j}`} data-mark={(mark && mark[0] === i && mark[1] === j) || undefined}>
                  {at ? signed(v) : <Scrub value={v} min={-12} max={12} px={14} label={`Entry in row ${i + 1}, column ${j + 1}`} on={(x) => own(m.map((q, a) => (a === i ? q.map((y, b) => (b === j ? x : y)) : q)))} />}
                </span>
              )),
            )}
          </div>
        </div>
        <div className="duo__say" style={{ "--say": "14em" } as CSSProperties}>
          <p>
            Step <Scrub value={at} min={0} max={all.length - 1} px={16} label="The step" on={go} /> of {all.length - 1}
          </p>
          <div aria-live="polite">
            <p className="big">{say}</p>
            {end && (
              <p>
                With the rows as relations, the group is{" "}
                {orders.length + free === 0
                  ? "trivial"
                  : [...orders.map((d, i) => (
                      <span key={i}>
                        <i>C</i>
                        <sub>{d}</sub>
                      </span>
                    )), ...Array.from({ length: free }, () => "ℤ")].map((x, i) => (
                      <span key={i}>
                        {i > 0 && " × "}
                        {x}
                      </span>
                    ))}
                .
              </p>
            )}
          </div>
          <div className="hands__acts">
            <Choose names={["next step", "from the beginning"]} at={-1} on={(i) => go(i ? 0 : Math.min(at + 1, all.length - 1))} label="Steps" />
          </div>
        </div>
      </div>
    </>
  );
}
