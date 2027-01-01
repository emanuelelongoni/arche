"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { FF, QQ, kernel, mod, q, rank, solve, type Q } from "../lin-shared/exact";
import { Combination, Vector } from "../lin-shared/parts";
import { inWholes } from "../lin-bases/names";
import "../lin-shared/parts.css";

const TEXT = { a: [[1, 1, 1], [0, 1, -1], [1, 2, 0]], b: [3, 0, 3] };
const FIELDS = [0, 2, 3, 5];
const XYZ = "xyz";
/** The direction with its last nonzero number positive, as (−2, 1, 1) in the text. */
const upwards = (v: number[]) => (v.findLast((n) => n)! < 0 ? v.map((n) => -n || 0) : v);
const whole = (v: number[]) => v.map((n): Q => q(n));

/** Three equations for three unknowns. With `right` only the right sides can be pulled, with `all` everything, over the field of the reader's choice. */
export default function OwnSystem({ show = "right" }: { show?: "right" | "all" }) {
  const [{ a, b }, set] = useState(TEXT);
  const [p, over] = useState(0);
  const F = FF(p || 2);
  const [A, B] = [a.map(whole), whole(b)];
  const way: { x?: Q[]; witness?: Q[] } = p ? (({ x, witness }) => ({ x: x && whole(x), witness: witness && whole(witness) }))(solve(F, a, b)) : solve(QQ, A, B);
  const free = p ? kernel(F, a) : kernel(QQ, A).map(inWholes).map(upwards);
  const r = p ? rank(F, a) : rank(QQ, A);
  const d = 3 - r;
  const flip = (way.witness?.find(([n]) => n)?.[0] ?? 1) < 0;
  const contra = (way.witness ?? []).map((c) => (flip ? QQ.neg(c) : c));
  const [lo, hi] = p ? [0, p - 1] : [-9, 9];
  const names = ["the first", "the second", "the third"];
  const pick = (i: number) => {
    const n = FIELDS[i];
    over(n);
    if (n) set({ a: a.map((s) => s.map((v) => mod(v, n))), b: b.map((v) => mod(v, n)) });
  };
  return (
    <>
      {show === "all" && (
        <p>
          Pull at all numbers. You calculate{" "}
          {p ? `with the remainders by ${p}` : "with rational numbers"}.
        </p>
      )}
      {show === "all" && <Choose names={["rational numbers", "remainders by 2", "by 3", "by 5"]} at={FIELDS.indexOf(p)} on={pick} label="The field" />}
      <div className="duo duo--even">
        <div className="forms">
          {a.map((s, i) => (
            <p key={i}>
              {show === "right" ? (
                <Combination of={s.map((n, j) => ({ c: q(n), v: <i>{XYZ[j]}</i> }))} />
              ) : (
                s.map((n, j) => (
                  <span key={j}>
                    {j > 0 && " + "}
                    <Scrub value={n} min={lo} max={hi} px={18} label={`Equation ${i + 1}, number at ${XYZ[j]}`} on={(to) => set({ a: a.map((o, k) => (k === i ? o.map((v, l) => (l === j ? to : v)) : o)), b })} />
                    &thinsp;<i>{XYZ[j]}</i>
                  </span>
                ))
              )}{" "}
              = <Scrub value={b[i]} min={lo} max={hi} px={18} label={`Right side ${i + 1}`} on={(to) => set({ a, b: b.map((v, k) => (k === i ? to : v)) })} />
            </p>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": show === "right" ? "9em" : "14em" } as React.CSSProperties}>
          {way.x ? (
            <>
              <p className="big">{d ? (p ? `${p ** d} solutions.` : "Infinitely many solutions.") : "Exactly one solution."}</p>
              <p>
                {d ? "One is " : "It is "}
                <Vector v={way.x} />.{" "}
                {d > 0 && (
                  <>
                    To it one may add {d === 3 ? "anything" : <>any multiple of {free.map((v, i) => <span key={i}>{i > 0 && " and any of "}<Vector v={whole(v)} /></span>)}</>}.
                  </>
                )}
              </p>
            </>
          ) : (
            <>
              <p className="big">No solution.</p>
              <p>
                Take <Combination of={contra.map((c, i) => ({ c, v: names[i] }))} />. On the left everything cancels, and it says 0 = {flip ? "−1" : "1"}.
              </p>
            </>
          )}
          {show === "right" ? (
            <p>{way.x ? "Change one right side. Then change another one so that there are solutions again." : "The first two add up to the third on the left. So they must on the right."}</p>
          ) : (
            <p>
              {r} {r === 1 ? "pivot" : "pivots"}, and {d} free {d === 1 ? "unknown" : "unknowns"}.{" "}
              {p ? `Of the ${p ** 3} right sides, ${p ** r} ${p ** r === 1 ? "has" : "have"} solutions, and each of these ${p ** d === 1 ? "has one" : `has ${p ** d}`}.` : d ? (way.x ? "Never two or three: with two solutions there is a whole line of them." : "With another right side there would be infinitely many.") : "So every right side has exactly one solution."}
            </p>
          )}
        </div>
      </div>
    </>
  );
}
