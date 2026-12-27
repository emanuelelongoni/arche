"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { SAYS, TERMS, given, inserted } from "./insert";
import "../alg-shared/small.css";

const Q = 6;
const Said = ({ yes }: { yes: boolean }) => <b style={{ color: yes ? "var(--canopy-deep)" : "var(--miss)" }}>{yes ? "true" : "false"}</b>;

/** Insert the name, or give the thing: on a clock with six hours the two agree unless a letter is caught. */
export default function Caught() {
  const [s, setS] = useState(1);
  const [t, setT] = useState(3);
  const [y, setY] = useState(3);
  const [z, setZ] = useState(4);
  const term = TERMS[t];
  const m = term.v(y, z) % Q;
  const [a, b] = [inserted(s, t, z, Q), given(s, t, y, z, Q)];
  const all = [0, 1, 2, 3, 4, 5].flatMap((i) => [0, 1, 2, 3, 4, 5].map((j) => inserted(s, t, j, Q) === given(s, t, i, j, Q))).every(Boolean);
  return (
    <>
      <p>
        On a clock with six hours, let y be <Scrub value={y} min={0} max={Q - 1} label="The value of y" on={setY} /> and z be <Scrub value={z} min={0} max={Q - 1} label="The value of z" on={setZ} />. What shall be said of x, and which term is put in its place?
      </p>
      <Choose names={SAYS.map((x) => x.name)} at={s} on={setS} label="What is said of x" />
      <Choose names={TERMS.map((x) => x.name)} at={t} on={setT} label="The term" />
      <div className="verdicts" style={{ marginTop: 18 }} aria-live="polite">
        <span>Give the thing:</span>
        <span>
          ∃y {SAYS[s].eq("x")}, with {m} for x. This is <Said yes={b} />.
        </span>
        <span>Insert the name:</span>
        <span>
          ∃y {SAYS[s].eq(term.name)}. This is <Said yes={a} />.
        </span>
      </div>
      <div style={{ minHeight: "8em" }} aria-live="polite">
        <p className="big">{term.caught ? (a === b ? "Caught, and nobody notices." : "The letter y was caught.") : "Nothing is caught."}</p>
        <p>
          {term.caught
            ? `Inside, y is not ${y} any more. It runs through all hours. Give the bound letter another name first: ∃u ${SAYS[s].eq(term.name, "u")}, and this is ${b ? "true" : "false"}.`
            : `${term.name === "1" ? "In the term 1 no letter occurs" : "The quantifier does not touch the letter z"}, so the term keeps its value ${m} inside. The two always agree.`}
        </p>
        <p>{term.caught ? (all ? "Here the two agree for all values of y. This is an accident of this clock and this formula." : a === b ? "For another y the two are different. Pull it." : "") : ""}</p>
      </div>
    </>
  );
}
