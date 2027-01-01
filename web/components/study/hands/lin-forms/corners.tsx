"use client";

import { useState } from "react";
import { Choose, Mixed, Scrub, kept, signed } from "../kit";
import { say } from "../lin-det/parts";
import { q } from "../lin-shared/exact";
import { Ratio, Triple, and } from "../lin-shared/parts";
import { corners, diagonal, full, value3, witness, type Sym3 } from "./quadratic";
import "./corners.css";

const GIVEN: { name: string; m: Sym3 }[] = [
  { name: "plus on the diagonal", m: [1, 2, 0, 1, 1, 3] },
  { name: "three arrows", m: [2, -1, -1, 2, 0, 2] },
  { name: "nothing in a corner", m: [0, 0, 0, 1, 0, -1] },
  { name: "just flat", m: [2, -1, -1, 2, -1, 2] },
];
const own = kept<{ m: Sym3 }>({ m: GIVEN[0].m });
const AT = [[0, 1, 2], [1, 3, 4], [2, 4, 5]];
const PUSH = [0, 1 / 16, 1 / 8, 1 / 4, 1 / 2, 1, 2, 3, 4];

/** The reader's own symmetric matrix: the signs from the corner determinants (`signs`), or a little push along the diagonal (`push`). */
export default function Corners({ show = "signs" }: { show?: "signs" | "push" }) {
  const { m } = own.use();
  const [step, setStep] = useState(1);
  const e = show === "push" ? PUSH[step] : 0;
  const A = full(m);
  const d = corners(A.map((r, i) => r.map((x, j) => (i === j ? x + e : x))));
  const c = diagonal(A);
  const [plus, minus] = [c.filter((x) => x[0] > 0).length, c.filter((x) => x[0] < 0).length];
  const none = d.findIndex((x) => !x);
  const bad = minus || plus < 3 ? witness(A, minus > 0) : null;
  const cell = (i: number, j: number) => {
    const k = AT[i][j];
    return j < i ? (
      <span key={`${i}${j}`} className="corner__same">
        {signed(m[k])}
      </span>
    ) : (
      <Scrub key={`${i}${j}`} value={m[k]} min={-4} max={4} px={18} label={`Entry in row ${i + 1}, column ${j + 1}`} on={(n) => own.set({ m: m.map((x, l) => (l === k ? n : x)) as Sym3 })} />
    );
  };
  return (
    <>
      <p>{show === "signs" ? "Change the entries. The matrix stays symmetric. Or begin with" : "Your matrix again. Now push it a little: add the same number ε to each place of the diagonal."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.m.join() === m.join())} on={(i) => own.set({ m: GIVEN[i].m })} label="A matrix to begin with" />
      <div className="duo">
        <div className="corner">
          <div className="corner__m">{[0, 1, 2].flatMap((i) => [0, 1, 2].map((j) => cell(i, j)))}</div>
          <div className="corner__d">
            {d.map((x, i) => (
              <p key={i} data-sign={Math.sign(x)}>
                <i>
                  d<sub>{i + 1}</sub>
                </i>{" "}
                = {Number.isInteger(x) ? signed(x) : `${x < 0 ? "−" : ""}${Math.abs(x).toFixed(3)}`}
              </p>
            ))}
          </div>
          {show === "push" && (
            <p>
              <i>ε</i> = <Scrub value={step} min={0} max={8} px={20} label="The push" show={(k) => <Mixed v={PUSH[k]} />} on={setStep} />
            </p>
          )}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {show === "signs" ? (
            none < 0 ? (
              <>
                <p>
                  No <i>d</i> is 0. So the coefficients are {and([q(d[0]), q(d[1], d[0]), q(d[2], d[1])].map((x, i) => <Ratio key={i} v={x} />))}.
                </p>
                <p className="big">{minus ? `${3 - minus} plus, ${minus} minus.` : "Three plus signs: positive definite."}</p>
                {bad && (
                  <p>
                    {A.every((r, i) => r[i] > 0) ? "The diagonal is all positive, and still" : "For example"} <i>q</i>
                    <Triple v={bad} /> = {signed(value3(A, bad))}.
                  </p>
                )}
              </>
            ) : (
              <>
                <p className="big">{say(`*d*${"₁₂₃"[none]} = 0. The next sign cannot be read off.`)}</p>
                <p>
                  Complete the squares, and you find {plus} plus, {minus} minus and {3 - plus - minus} {3 - plus - minus === 1 ? "zero" : "zeros"}.
                  {bad && (
                    <>
                      {" "}
                      <i>q</i>
                      <Triple v={bad} /> = {signed(value3(A, bad))}.
                    </>
                  )}
                </p>
                {minus > 0 && d.every((x) => x >= 0) && <p>All three determinants are at least 0, but the form has negative values.</p>}
              </>
            )
          ) : (
            <>
              <p className="big">{d.every((x) => x > 0) ? "With this push the form is positive definite." : "With this push it is not positive definite."}</p>
              <p>
                {minus ? (
                  <>
                    {say(e && d.every((x) => x > 0) ? "But make the push smaller, and it is lost." : "A small push does not help.")} Without a push <i>q</i>
                    <Triple v={bad!} /> = {signed(value3(A, bad!))} is negative.
                  </>
                ) : plus === 3 ? (
                  "It is so without a push, and every push makes it more so."
                ) : (
                  <>
                    {e ? "And every push will do, however small." : "But every push will do, however small."} So your form is never negative. It is 0 somewhere: <i>q</i>
                    <Triple v={bad!} /> = 0.
                  </>
                )}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
