"use client";

import { useState } from "react";
import { Choose, Scrub, kept, signed } from "../kit";
import { PICKS, factor, sign, term, total, way, type Pick, type Three } from "./terms";
import { say } from "./parts";
import "./own-terms.css";

const GIVEN: { name: string; m: Three }[] = [
  { name: "three vectors", m: [[2, 1, 0], [1, 1, 3], [1, 0, 2]] },
  { name: "two are equal", m: [[2, 1, 1], [2, 1, 1], [0, 1, 3]] },
  { name: "a staircase", m: [[2, 0, 0], [1, 3, 0], [2, 1, 1]] },
  { name: "all in one plane", m: [[1, 2, 0], [2, 1, 0], [1, 1, 0]] },
];
/** The reader's own three vectors, by their coordinates. */
const own = kept<{ m: Three }>({ m: GIVEN[0].m });
const NAMES = ["u", "v", "w"];
const DOWN = "₁₂₃";
const omega = (p: Pick) => `ω(${p.map((r) => `b${DOWN[r]}`).join(", ")})`;
const par = (n: number) => (n < 0 ? `(${signed(n)})` : `${n}`);
const COUNT = ["None", "One", "Two", "Three", "Four", "Five", "Six"];

/** The 27 terms for the reader's own vectors: all of them (`all`), or the pairs that cancel if the first two vectors are equal (`pairs`). */
export default function OwnTerms({ show = "all" }: { show?: "all" | "pairs" }) {
  const mine = own.use().m;
  const pairs = show === "pairs";
  const m = pairs ? [mine[0], mine[0], mine[2]] : mine;
  const [at, setAt] = useState<Pick>(pairs ? [0, 1, 2] : [1, 2, 0]);
  const partner: Pick = [at[1], at[0], at[2]];
  const live = PICKS.filter((p) => term(m, p));
  const twice = [0, 1, 2].find((r) => at.filter((x) => x === r).length > 1);
  const steps = way(at);
  const put = (c: number, r: number, n: number) => own.set({ m: mine.map((v, i) => (i === c ? v.map((x, k) => (k === r ? n : x)) : v)) });
  const sum = live.map((p, i) => `${i ? (term(m, p) < 0 ? " − " : " + ") : term(m, p) < 0 ? "−" : ""}${Math.abs(term(m, p))}`).join("");
  return (
    <>
      <p>{pairs ? say("Your vectors again, but now *v* is equal to *u*. Touch a cell with a number, and see its partner.") : "Change the numbers. Each of the 27 cells is one term. Touch a cell to see where it comes from. Or begin with"}</p>
      {!pairs && <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.m.join() === mine.join())} on={(i) => own.set({ m: GIVEN[i].m })} label="Vectors to begin with" />}
      <div className="terms">
        <div className="terms__in">
          {NAMES.map((name, c) => (
            <p key={name}>
              <i>{name}</i> ={" "}
              {[0, 1, 2].map((r) => (
                <span key={r} className={at[c] === r ? "terms__part terms__part--on" : "terms__part"}>
                  {r > 0 && "+ "}
                  {pairs && c === 1 ? <b>{signed(m[c][r])}</b> : <Scrub value={m[c][r]} min={-3} max={3} px={18} label={`Part of ${name} at b${r + 1}`} on={(n) => put(c, r, n)} />} b{DOWN[r]}
                </span>
              ))}
            </p>
          ))}
        </div>
        <div className="terms__cube" role="group" aria-label="The 27 terms">
          {[0, 1, 2].map((i) => (
            <div key={i}>
              <span className="lab">
                b{DOWN[i]} from <i>u</i>
              </span>
              <div className="terms__sq">
                {PICKS.filter((p) => p[0] === i).map((p) => {
                  const t = term(m, p);
                  return (
                    <button
                      key={p.join("")}
                      type="button"
                      data-kind={sign(p) ? (t > 0 ? "plus" : t < 0 ? "minus" : "zero") : "twice"}
                      data-partner={(pairs && sign(at) !== 0 && p.join() === partner.join()) || undefined}
                      aria-pressed={p.join() === at.join()}
                      aria-label={`The term with ${p.map((r) => `b${r + 1}`).join(", ")}: ${t}`}
                      onClick={() => setAt(p)}
                    >
                      {sign(p) ? signed(t) : "·"}
                    </button>
                  );
                })}
              </div>
            </div>
          ))}
        </div>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p>
          The chosen term is {[0, 1, 2].map((c) => par(m[c][at[c]])).join(" · ")} · {omega(at)}
          {twice !== undefined
            ? `. It is 0, because b${DOWN[twice]} stands there ${at.every((x) => x === twice) ? "three times" : "twice"}.`
            : `. ${steps.length === 1 ? "The order is right already" : `${steps.length === 2 ? "One exchange leads" : "Two exchanges lead"} to the right order: ${steps.map((p) => p.map((r) => r + 1).join(" ")).join(" → ")}`}. So it is ${signed(term(m, at))} · ${omega([0, 1, 2])}.`}
        </p>
        {pairs ? (
          <p className="big">
            {twice !== undefined ? "A cell with a dot needs no partner. It is 0 by itself." : `Its partner exchanges the parts of u and v. It has the same product ${signed(factor(m, partner))} and the other sign: ${signed(term(m, at))} and ${signed(term(m, partner))} cancel.`}
          </p>
        ) : (
          <>
            <p className="big">
              {live.length > 1 ? `${sum} = ${signed(total(m))}.` : ""} So <i>ω</i>(<i>u</i>, <i>v</i>, <i>w</i>) = {signed(total(m))} · {omega([0, 1, 2])}.
            </p>
            <p>
              {live.length === 6 ? "All six terms are at work." : `${COUNT[live.length]} of the six terms ${live.length === 1 ? "is" : "are"} left. In the others a coordinate is 0.`}
              {total(m) === 0 && live.length > 0 ? " Together they cancel." : ""}
            </p>
          </>
        )}
      </div>
    </>
  );
}
