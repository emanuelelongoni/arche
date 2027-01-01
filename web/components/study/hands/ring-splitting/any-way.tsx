"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, mod } from "../ring-quotient/integers";
import { inside, multiples } from "./idempotents";
import "./any-way.css";

const SIZES = [30, 60, 36, 16];

/** Split the integers modulo n with one idempotent after the other, in any order. */
export default function AnyWay() {
  const [n, to] = useState(30);
  const [pieces, cut] = useState([1]);
  const [before, keep] = useState<{ n: number; first: number; end: string } | null>(null);
  const [first, begin] = useState(0);
  const open = pieces.some((e) => inside(e, n).length);
  const end = and([...pieces].sort((a, b) => a - b));
  const fresh = (m = n) => (to(m), cut([1]), begin(0));
  const split = (e: number, f: number) => {
    cut(pieces.flatMap((p) => (p === e ? [f, mod(e - f, n)] : [p])));
    if (!first) begin(f);
  };
  return (
    <>
      <p>
        I split the ring ℤ/<Scrub value={n} min={2} max={60} label="The modulus" on={fresh} />. Press one of the idempotents of a piece to split it.
      </p>
      <Choose names={SIZES.map((s) => `ℤ/${s}`)} at={SIZES.indexOf(n)} on={(i) => fresh(SIZES[i])} label="A ring to begin with" />
      <div className="pieces">
        {pieces.map((e) => {
          const [all, cuts] = [multiples(e, n), inside(e, n)];
          return (
            <div key={e} data-done={!cuts.length || undefined}>
              <span>
                {`{${all.length > 6 ? `${all.slice(0, 4).join(", ")}, …, ${all.at(-1)}` : all.join(", ")}}`} <small>with the identity {e}</small>
              </span>
              <span className="pieces__cuts">
                {cuts.map((f) => (
                  <button key={f} type="button" aria-label={`Split with ${f}`} onClick={() => split(e, f)}>
                    {f}
                  </button>
                ))}
              </span>
            </div>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">
          {open ? (pieces.length === 1 ? "One piece so far." : `${pieces.length} pieces so far, and not all are done.`) : pieces.length === 1 ? "This ring does not split at all." : `The end. The pieces have the identities ${end}.`}
        </p>
        <p>
          {open
            ? pieces.length === 1
              ? "The one you press becomes the identity of one piece, and 1 minus it that of the other."
              : `Their identities add up to 1: ${pieces.join(" + ")} = ${pieces.reduce((a, b) => a + b, 0)}, which is 1 modulo ${n}.`
            : pieces.length === 1
              ? `Its only idempotents are 0 and 1.`
              : before?.n === n && before.first !== first
                ? `Last time you began with ${before.first}, now with ${first}. ${before.end === end ? "The pieces at the end are the same." : ""}`
                : `You began with ${first}. Begin again with another one, and compare the end.`}
        </p>
      </div>
      <p className="hands__acts">
        {pieces.length > 1 && (
          <button
            type="button"
            className="drill__link"
            onClick={() => {
              if (!open) keep({ n, first, end });
              fresh();
            }}
          >
            Begin again
          </button>
        )}
      </p>
    </>
  );
}
