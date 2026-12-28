"use client";

import { Fragment } from "react";
import { Scrub, kept } from "../kit";
import { derivative, inBrackets, reduce, text } from "../ring-factoring/polynomials";
import { Choose, Say, Up, and, raised } from "../ring-shared/parts";
import { FACTORS, lost } from "./divisor";

/** How often each of the three factors is taken. */
const own = kept({ e: [0, 1, 2] });
const field = kept({ p: 2 });
const GIVEN = { zero: [[0, 1, 2], [3, 1, 0], [1, 1, 1]], prime: [[3, 2, 0], [0, 1, 2], [2, 0, 2], [1, 1, 1]] };
const NAMES = FACTORS.map((f) => inBrackets(f));
const product = (e: number[]) => {
  const one = e.findIndex(Boolean);
  if (e.reduce((a, b) => a + b, 0) === 1) return text(FACTORS[one]);
  return e.flatMap((k, i) => (k ? [`${NAMES[i]}${k > 1 ? raised(k) : ""}`] : [])).join(" · ") || "1";
};

/** One copy of each factor is lost in f′. The reader says how often each occurs, and the divisions do not know it. */
export default function OwnRemove({ over = "zero" }: { over?: "zero" | "prime" }) {
  const { e } = own.use();
  const chosen = field.use().p;
  const p = over === "prime" ? chosen : 0;
  const { f, d, times } = lost(e, p);
  const slope = p ? reduce(derivative(f), p) : derivative(f);
  const left = e.map((k, i) => k - times[i]);
  const missed = e.map((k, i) => (left[i] ? 0 : k));
  const gone = missed.flatMap((k, i) => (k ? [NAMES[i]] : []));
  const none = !e.some(Boolean);
  return (
    <Up>
      <p>
        {p > 0 && (
          <>
            Modulo <Scrub value={p} min={2} max={3} px={34} label="The prime" on={(v) => field.set({ p: v })} />, let{" "}
          </>
        )}
        <i>f</i> ={" "}
        {NAMES.map((n, i) => (
          <Fragment key={n}>
            {i > 0 && " "}
            <span style={{ whiteSpace: "nowrap" }}>
              {i > 0 && "· "}
              {n}
              <sup>
                <Scrub value={e[i]} min={0} max={i < 2 ? 4 : 3} px={24} label={`Exponent of ${n}`} on={(v) => own.set({ e: e.map((x, k) => (k === i ? v : x)) })} />
              </sup>
            </span>
          </Fragment>
        ))}
        .
      </p>
      <Choose names={GIVEN[over].map(product)} at={GIVEN[over].findIndex((x) => x.join() === e.join())} on={(i) => own.set({ e: GIVEN[over][i] })} label="A polynomial to begin with" />
      <p>
        f = {text(p ? reduce(f, p) : f)}
        <br />
        f′ = {text(slope)}
        <br />
        D = {text(d)}
      </p>
      <Say high="9em">
        <p className="big">
          D = {product(times)}, so f/D = {product(left)}.
        </p>
        <p>
          {none
            ? "f is constant and has no factors."
            : gone.length
              ? `${and(gone)} ${gone.length > 1 ? "are" : "is"} missing in f/D, because ${gone.length > 1 ? "the exponents are" : "the exponent is"} divisible by ${p}. What is missed is (${product(missed.map((k) => k / p))})${raised(p)}.`
              : e.every((k) => k < 2)
                ? "No factor occurs twice. D is constant, and f/D is f."
                : `Every factor of f occurs in f/D exactly once.${p ? ` No exponent is divisible by ${p}.` : ""}`}
        </p>
        <p>Only f was used for D: its derivative, and divisions with remainder.</p>
      </Say>
    </Up>
  );
}
