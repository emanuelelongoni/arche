"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { QQ, q, rank, solve } from "../lin-shared/exact";
import { Combination, Vector } from "../lin-shared/parts";
import { CX, CY, Sheet, to } from "../lin-shared/sheet";
import "./systems.css";

const GIVEN = [
  { name: "4, 0, 4", e: [[1, 1, 4], [1, -1, 0], [3, 1, 4]] },
  { name: "4, 0, 8", e: [[1, 1, 4], [1, -1, 0], [3, 1, 8]] },
  { name: "two parallel", e: [[1, 1, 3], [1, 1, -1], [1, -2, 0]] },
  { name: "one line three times", e: [[1, 2, 2], [2, 4, 4], [-1, -2, -2]] },
];
const S = 42;
const NAMES = ["the first", "the second", "the third"];

/** Three equations for two unknowns, as lines in the plane: a common point, or a combination that says 0 = 1. */
export default function OwnLines() {
  const [e, set] = useState(GIVEN[0].e);
  const A = e.map(([a, b]) => [q(a), q(b)]);
  const { x, witness } = solve(QQ, A, e.map((r) => q(r[2])));
  const r = rank(QQ, A);
  const flat = e.some(([a, b]) => !a && !b);
  const used = witness?.filter(([n]) => n).length ?? 0;
  const flip = (witness?.find(([n]) => n)?.[0] ?? 1) < 0;
  const line = ([a, b, c]: number[]) => {
    const l = a * a + b * b;
    const at = [(a * c) / l, (b * c) / l];
    const u = 14 / Math.sqrt(l);
    return `M${to([at[0] - b * u, at[1] + a * u], S)}L${to([at[0] + b * u, at[1] - a * u], S)}`;
  };
  return (
    <>
      <p>Pull at the numbers. Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.e.join(";") === e.join(";"))} on={(i) => set(GIVEN[i].e)} label="Equations to begin with" />
      <div className="duo">
        <Sheet s={S} label="Three lines in the plane">
          <svg x={0} y={0} width={480} height={420} viewBox="0 0 480 420" overflow="hidden">
            {e.map((o, i) => (o[0] || o[1]) !== 0 && <path key={i} d={line(o)} className={`row3 row3-${i}`} />)}
            {x && r === 2 && <circle cx={CX + (x[0][0] / x[0][1]) * S} cy={CY - (x[1][0] / x[1][1]) * S} r={9} className="found" />}
          </svg>
        </Sheet>
        <div>
          <div className="forms forms--row3">
            {e.map((o, i) => (
              <p key={i} data-key={i}>
                <span>
                  {o.map((n, j) => (
                    <span key={j}>
                      {j === 1 ? " + " : j === 2 ? " = " : ""}
                      <Scrub value={n} min={-9} max={9} px={18} label={`Equation ${i + 1}, ${["number at x1", "number at x2", "right side"][j]}`} on={(v) => set(e.map((s, k) => (k === i ? s.map((m, l) => (l === j ? v : m)) : s)))} />
                      {j < 2 && (
                        <i>
                          &thinsp;x<sub>{j + 1}</sub>
                        </i>
                      )}
                    </span>
                  ))}
                </span>
              </p>
            ))}
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
            {x ? (
              <>
                <p className="big">{r === 2 ? "They have one common point." : r ? "All of them hold on one line." : "Everything is a solution."}</p>
                <p>
                  {r === 2 ? (
                    <>
                      It is <Vector v={x} />. So no combination can say 0 = 1.
                    </>
                  ) : r ? (
                    "Each equation is a multiple of one of them."
                  ) : (
                    "All three equations say 0 = 0."
                  )}
                </p>
              </>
            ) : (
              <>
                <p className="big">No point lies on all three.</p>
                <p>
                  Take <Combination of={witness.map((c, i) => ({ c: flip ? QQ.neg(c) : c, v: NAMES[i] }))} />. It says 0 = {flip ? "−1" : "1"}.
                </p>
                <p>{used === 3 ? "All three equations are needed." : used === 2 ? "Two of them are enough: their lines are parallel." : "One is enough: its left side is 0, and its right side is not."}</p>
              </>
            )}
            {flat && x && <p>An equation 0 = 0 is no line. It holds everywhere.</p>}
          </div>
        </div>
      </div>
    </>
  );
}
