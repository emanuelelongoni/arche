"use client";

import { Fragment } from "react";
import { Choose, Scrub, kept } from "../kit";
import { QQ, q } from "../lin-shared/exact";
import { Combination, OwnTable, Triple } from "../lin-shared/parts";
import { exact, ofOperator, ofVector, walk } from "../lin-shared/poly";
import { Exact, Polynomial } from "../lin-shared/written";
import "../lin-invariant/invariant.css";

const GIVEN = [
  { name: "1, 2 and 3", a: [[1, 0, 0], [0, 2, 0], [0, 0, 3]] },
  { name: "1, 1 and 2", a: [[1, 0, 0], [0, 1, 0], [0, 0, 2]] },
  { name: "the axes change places", a: [[0, 0, 1], [1, 0, 0], [0, 1, 0]] },
  { name: "a staircase", a: [[0, 1, 0], [0, 0, 1], [0, 0, 0]] },
];
const own = kept({ a: GIVEN[0].a, v: [1, 1, 0] });
const T = (k: number) => (
  <>
    {k > 0 && <i>T</i>}
    {k > 1 && <sup>{k}</sup>}
    <i>v</i>
  </>
);

/** An operator and a vector of the reader's own: what does the vector reach, and what is its equation? With `matrix`: which matrix belongs to it? */
export default function OwnReach({ show = "reach" }: { show?: "reach" | "matrix" }) {
  const { a, v } = own.use();
  const A = exact(a);
  const start = v.map((n) => q(n));
  const path = walk(A, start);
  const f = ofVector(A, start);
  const g = ofOperator(A);
  const k = f.length - 1;
  const most = g.length - 1;
  const companion = Array.from({ length: k }, (_, i) => Array.from({ length: k }, (_, j) => (j === k - 1 ? QQ.neg(f[i]) : q(i === j + 1 ? 1 : 0))));
  const names = Array.from({ length: k }, (_, i) => i);
  return (
    <>
      <p>{show === "reach" ? "Pull at the operator and at the vector. Or begin with" : "Your operator and your vector are still here. Or begin with"}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a.join(";") === a.join(";"))} on={(i) => own.set({ a: GIVEN[i].a })} label="An operator to begin with" />
      <div className="named__row">
        <span className="named">
          <i>T</i> = <OwnTable of={a} on={(x) => own.set({ a: x })} min={-4} max={4} />
        </span>
        <span className="named">
          <i>v</i> ={" "}
          <span className="tab tab--own" style={{ "--cols": 1 } as React.CSSProperties}>
            {v.map((n, i) => (
              <span key={i}>
                <Scrub value={n} min={-4} max={4} px={18} label={`v, entry ${i + 1}`} on={(to) => own.set({ v: v.map((o, j) => (j === i ? to : o)) })} />
              </span>
            ))}
          </span>
        </span>
        {show === "matrix" && k > 0 && (
          <span className="named">
            <span>
              in the basis{" "}
            {names.map((i) => (
              <Fragment key={i}>
                {i > 0 && ", "}
                {T(i)}
              </Fragment>
            ))}
            :
            </span>
            <Exact of={companion} />
          </span>
        )}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
        {show === "matrix" ? (
          k ? (
            <>
              <p className="big">{k === 3 ? "This is the companion matrix of your vector." : `Your vector reaches only dimension ${k}, and there it has this matrix.`}</p>
              <p>
                In the last column stands where the road leads back: {T(k)} = <Combination of={names.map((i) => ({ c: QQ.neg(f[i]), v: T(i) }))} />.
              </p>
              <p>{k === 3 ? "Take another vector that reaches everything. The matrix stays the same, since it depends only on the polynomial." : most === 3 ? "Another vector reaches all of the space. Can you find one?" : "For this operator no vector reaches all of the space."}</p>
            </>
          ) : (
            <p className="big">The vector 0 reaches nothing. Take another one.</p>
          )
        ) : (
          <>
            <p className="big">{k === 3 ? "It reaches everything: v is cyclic." : k ? `It reaches a subspace of dimension ${k}.` : "It reaches only 0."}</p>
            <p>
              {k ? (
                <>
                  {T(0)}, {T(1)}, {T(2)} are <Triple v={path[0].map(([n]) => n)} />, <Triple v={path[1].map(([n]) => n)} />, <Triple v={path[2].map(([n]) => n)} />. The equation of <i>v</i> is <Polynomial of={f} />.
                </>
              ) : (
                <>Its equation is the constant 1.</>
              )}
            </p>
            <p>
              The equation of the operator is <Polynomial of={g} />. {k === 3 ? "It is the same." : k === most ? "It is the same. So no vector can do better." : "So another vector can do better."}
            </p>
          </>
        )}
      </div>
    </>
  );
}
