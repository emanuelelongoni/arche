"use client";

import { useState } from "react";
import { EIGHT, INTO, common, goes, left } from "./square";
import "./base.css";

const NAMES = ["c", "ic", "−c", "−ic"];
const at = (k: number, r = 26) => [40 + r * Math.cos((k * Math.PI) / 2), 40 - r * Math.sin((k * Math.PI) / 2)].map((v) => +v.toFixed(1));
const list = (o: string[]) => (o.length < 2 ? o[0] : `${o.slice(0, -1).join(", ")} and ${o.at(-1)}`);
const said = (a: number, e: number) => `${a || e < 0 ? (a ? `c ↦ ${NAMES[a]}` : "c stays") : "the identity"}${a || e < 0 ? (e < 0 ? ", i ↦ −i" : ", i stays") : ""}`;

/** The reader says what may be used as a coefficient, and sees which of the eight symmetries of the four roots of X⁴ − 2 are left. */
export default function Base() {
  const [on, put] = useState(INTO.map(() => false));
  const [one, look] = useState(1);
  const still = left(on);
  const n = still.filter(Boolean).length;
  const field = common(still);
  const chosen = INTO.filter((_, i) => on[i]).map((x) => x.name);
  const { a, e } = EIGHT[one];
  const breaks = INTO.filter((x, i) => on[i] && !x.fixed({ a, e, t: 1 }) && !x.fixed({ a, e, t: -1 })).map((x) => x.name);
  const [three, six] = [on[4], on[5]];
  return (
    <>
      <p>What may be used as a coefficient, besides the rational numbers? The base E is the field that they generate.</p>
      <div className="choose" role="group" aria-label="What the base contains">
        {INTO.map((x, i) => (
          <button key={x.name} type="button" aria-pressed={on[i]} onClick={() => put(on.map((o, j) => (j === i ? !o : o)))}>
            {x.name}
          </button>
        ))}
      </div>
      <div className="duo duo--even">
        <div className="eight">
          {EIGHT.map((m, i) => (
            <button key={i} type="button" data-gone={!still[i] || undefined} aria-pressed={i === one} aria-label={`${said(m.a, m.e)}: ${still[i] ? "left" : "forbidden"}`} onClick={() => look(i)}>
              <svg viewBox="0 0 80 80" aria-hidden="true">
                <path d={`M${[0, 1, 2, 3].map((k) => at(goes(m, k)).join(" ")).join("L")}Z`} />
                {[0, 1, 2, 3].map((k) => (
                  <circle key={k} cx={at(goes(m, k))[0]} cy={at(goes(m, k))[1]} r={k === 0 ? 7 : k === 1 ? 7 : 3.5} data-root={k} />
                ))}
              </svg>
            </button>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13.5em" } as React.CSSProperties}>
          <p className="big">
            {n === 8 ? "All eight are left." : `${["", "One", "Two", "", "Four"][n]} of eight ${n === 1 ? "is" : "are"} left.`}
          </p>
          <p>
            {field === "ℚ"
              ? chosen.length
                ? `The base has ${chosen.length === 1 ? "a new number" : "new numbers"}, but it has only the rational numbers in common with L. So it forbids nothing.`
                : "So far the base is ℚ."
              : `The base and L have ${field === "L itself" ? "all of L" : field} in common, and only this matters.`}{" "}
            {three && six && !on[0] && !on[2] && !on[6] && "Neither √3 nor √6 alone forbids anything. But together they give √6 / √3 = √2."}
          </p>
          <p>
            The one that you have pressed: {said(a, e)}. {still[one] ? "It keeps every equation over this base." : breaks.length ? `It moves ${list(breaks.map((b) => (b.startsWith("all") ? "some real number" : b)))}, and the base forbids that.` : "It moves √2, and that lies in the base."}
          </p>
        </div>
      </div>
      <p className="lab">In each square the filled dot is where c goes, and the ring where ic goes. The faint ones are forbidden.</p>
    </>
  );
}
