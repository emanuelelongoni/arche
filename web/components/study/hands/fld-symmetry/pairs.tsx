"use client";

import { Choose, kept } from "../kit";
import { CASES, cases } from "./roots";
import { raised } from "../fld-shared/raised";
import "./pairs.css";

/** The pair of roots that the reader has pressed: yours, and mine. */
const own = kept({ which: 1, s: 0, t: 1 });
const ALL = CASES.map(cases);
const NUMBER = ["", "One case", "Two cases", "Three cases", "Four cases"];

/** All pairs of roots of one polynomial. Pressing one shows which others cannot be told apart from it (`cases`), or whether an automorphism leads from the one embedding to the other (`group`). */
export default function Pairs({ show = "cases" }: { show?: "cases" | "group" }) {
  const { which, s, t } = own.use();
  const c = CASES[which];
  const { of, count } = ALL[which];
  const n = c.at.length;
  const mine = of[s][t];
  const alike = of.flat().filter((k) => k === mine).length;
  const each = alike / n;
  const law = c.laws.find((l) => l.holds(s, t))!.says;
  return (
    <>
      <p>{show === "cases" ? "Your root is s, and mine is t. Both of us choose a root of" : "Here is your array again. A place stands for two embeddings x and y of ℚ(a), where x sends a to s, and y sends it to t. The number a is a root of"}</p>
      <Choose names={CASES.map((x) => raised(x.name))} at={which} on={(i) => own.set({ which: i, s: 0, t: Math.min(1, i + 1) })} label="Which polynomial" />
      <div className="duo duo--even">
        <div className="pairgrid" style={{ "--n": n } as React.CSSProperties}>
          <span className="pairgrid__s">s</span>
          <span className="pairgrid__t">t</span>
          {[...Array(n).keys()].reverse().map((j) => [
            <span key={j} className="keep">
              {c.letters[j]}
            </span>,
            ...c.letters.map((_, i) => (
              <button key={`${i},${j}`} type="button" aria-label={`s = ${c.letters[i]}, t = ${c.letters[j]}`} data-kind={of[i][j]} data-with={of[i][j] === mine || undefined} aria-pressed={i === s && j === t} onClick={() => own.set({ s: i, t: j })}>
                <i />
              </button>
            )),
          ])}
          <span />
          {c.letters.map((l) => (
            <span key={l} className="keep">
              {l.length > 9 ? "…" : l}
            </span>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": show === "cases" ? "14em" : "12.5em" } as React.CSSProperties}>
          {show === "cases" ? (
            <>
              <p className="lab">the case that you have pressed</p>
              <p className="big">{law}</p>
              <p>
                {alike} pairs satisfy the same equations as yours, and they are marked. For each s {each === 1 ? "there is one t" : `there are ${each} choices of t`} among them.
              </p>
              <p>
                {NUMBER[count]} in all. {count === n ? "So once your root is known, one equation is enough to say which one is mine. The field of one root contains all the others." : "So there are fewer cases than roots. In one of them several roots remain for me, and no equation in s and t with rational coefficients tells them apart."}
              </p>
            </>
          ) : (
            <>
              <p className="big">{s === t ? "x = y, and the identity leads there." : each === 1 ? "One automorphism g leads from x to y." : "No automorphism leads from x to y."}</p>
              <p>
                {s === t
                  ? "The main diagonal belongs to the identity."
                  : each === 1
                    ? `It is known from what it does with a: ${law.replace(/\bt = /, "g(a) = ").replace("st = ", "a · g(a) = ").replace(/s/g, "a")}. The marked places belong to it, one in each column and one in each row.`
                    : "The number t does not lie in ℚ(s), so x and y have different images."}
              </p>
              <p>{count === n ? `The field ℚ(a) is Galois over ℚ, and every place belongs to exactly one of its ${n} automorphisms.` : `The field ℚ(a) is not Galois over ℚ. It has ${c.laws.length - 1 === 1 ? "only the identity" : "two automorphisms, the identity and a ↦ −a"}, and the other places belong to none.`}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
