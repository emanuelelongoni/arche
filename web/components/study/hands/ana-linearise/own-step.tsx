"use client";

import type { ReactNode } from "react";
import { Choose, kept } from "../kit";
import { dec } from "../numbers";
import { OwnSquare, Square } from "../ana-plane/parts";
import { det, same, size, times, type Four } from "../ana-plane/two";
import { factor, inverted, squared } from "./sums";

const GIVEN: { name: string; A: Four; H: Four }[] = [
  { name: "the mirror, a step that vanishes", A: [1, 0, 0, -1], H: [0, 1, 1, 0] },
  { name: "the mirror, another step", A: [1, 0, 0, -1], H: [1, 0, 0, 0] },
  { name: "twice", A: [2, 0, 0, 2], H: [3, 1, -2, 1] },
  { name: "a shear", A: [1, 2, 0, 1], H: [1, 0, 2, 1] },
];
/** The reader's own matrix and the step from it. The step counts in hundredths. */
const own = kept({ A: GIVEN[0].A, H: GIVEN[0].H });
const Named = ({ name, of, digits }: { name: ReactNode; of: Four; digits: number }) => (
  <span>
    <Square of={of} show={(v) => dec(v, digits)} />
    <small>{name}</small>
  </span>
);

/** A step from a matrix, and what becomes of it when one squares (`square`) and when one takes the inverse (`inverse`). */
export default function OwnStep({ show = "square" }: { show?: "square" | "inverse" }) {
  const { A, H } = own.use();
  const h = times(0.01, H);
  const s = squared(A, h);
  const still = size(H) === 0;
  const k = still ? null : factor(s.step, h);
  const v = inverted(A, h);
  return (
    <>
      <p>{show === "square" ? "Take a matrix A of your own, and a small step H from it. Pull the numbers." : "Here is your matrix again, with your step. You may change both."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.A, A) && same(g.H, H))} on={(i) => own.set({ A: GIVEN[i].A, H: GIVEN[i].H })} label="A matrix and a step to begin with" />
      <div className="pl-sum">
        <span>
          <OwnSquare of={A} on={(x) => own.set({ A: x })} min={-3} max={3} name="A" />
          <small>A</small>
        </span>
        <span>
          <OwnSquare of={H} on={(x) => own.set({ H: x })} min={-9} max={9} show={(x) => dec(x / 100)} name="H" />
          <small>H</small>
        </span>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "12.5em" } as React.CSSProperties}>
        {show === "square" ? (
          <>
            <div className="pl-sum">
              <Named name="(A + H)²" of={s.all} digits={4} />
              <span>=</span>
              <Named name="A²" of={s.old} digits={0} />
              <span>+</span>
              <Named name="AH + HA" of={s.step} digits={2} />
              <span>+</span>
              <Named name="H²" of={s.rest} digits={4} />
            </div>
            <p className="big">
              {still
                ? "You have not moved yet."
                : size(s.step) < 1e-9
                  ? "Your step has vanished. Only the tiny H² is left of it."
                  : k !== null
                    ? k === 1
                      ? "Your step comes out as it went in."
                      : `Your step comes out ${dec(k, 0)} times as large.`
                    : "Your step comes out as another step, and not as a multiple of itself."}
            </p>
            <p>
              {still
                ? "Pull one of the numbers of H."
                : size(s.step) < 1e-9
                  ? size(A) === 0
                    ? "At the matrix 0 this happens to every step. For numbers it is the same: at 0 the slope of x² is 0."
                    : "For numbers this happens only at 0. Here A is not 0."
                  : k !== null
                    ? same(s.step, times(k, h)) && A[1] === 0 && A[2] === 0 && A[0] === A[3]
                      ? "This A is a multiple of 1, so it commutes with every step. Then all is as for numbers, and the factor is 2a."
                      : "Try other steps from the same A. Do they all come out with this factor?"
                    : "Compare H with AH + HA, entry by entry. The largest of them have the sizes " + dec(size(h)) + " and " + dec(size(s.step)) + "."}
            </p>
          </>
        ) : !v ? (
          <>
            <p className="big">{det(A) === 0 ? "Your A has no inverse." : "After this step there is no inverse."}</p>
            <p>The rule says nothing here. Change a number, so that ad − bc is not 0.</p>
          </>
        ) : (
          <>
            <div className="pl-sum">
              <Named name={<>(A + H)<sup>−1</sup> − A<sup>−1</sup></>} of={v.change} digits={4} />
              <span>≈</span>
              <Named name={<>−A<sup>−1</sup>HA<sup>−1</sup></>} of={v.rule} digits={4} />
            </div>
            <p className="big">{still ? "No step, no change." : `The rule is wrong by ${dec(v.error, 4)} at most, in any entry.`}</p>
            <p>
              {still ? (
                "Pull one of the numbers of H."
              ) : same(v.left, v.rule) ? (
                "For this step it does not matter on which side the two inverses stand. Try another step, or another A."
              ) : (
                <>
                  Whoever forgets the order and takes −A<sup>−2</sup>H gets <Square of={v.left} show={(x) => dec(x, 4)} />.
                </>
              )}
            </p>
          </>
        )}
      </div>
    </>
  );
}
