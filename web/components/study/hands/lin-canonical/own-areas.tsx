"use client";

import { Choose, kept, signed } from "../kit";
import { say } from "../lin-det/parts";
import { OwnTable } from "../lin-shared/parts";
import { area, least } from "./forms";
import "./own-areas.css";

const GIVEN = [
  { name: "a third one", A: [[1, -2], [3, -1]] },
  { name: "A", A: [[0, -5], [1, 0]] },
  { name: "B", A: [[-1, -3], [2, 1]] },
  { name: "with an eigenvector", A: [[1, 2], [2, 1]] },
];
const own = kept({ A: GIVEN[0].A });
const [XS, YS] = [[-3, -2, -1, 0, 1, 2, 3], [3, 2, 1, 0]];

/** The areas det(v, Av) of whole vectors v for a matrix of whole numbers of the reader's own. */
export default function OwnAreas() {
  const { A } = own.use();
  const { value, sure } = least(A);
  const [t, d] = [A[0][0] + A[1][1], A[0][0] * A[1][1] - A[0][1] * A[1][0]];
  const many = A[0][1] === 0 && A[1][0] === 0 && A[0][0] === A[1][1];
  return (
    <>
      <p>Four whole numbers of your own, or take</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.A.join() === A.join())} on={(i) => own.set({ A: GIVEN[i].A })} label="A matrix to begin with" />
      <div className="duo">
        <div>
          <p className="areas__own">
            <OwnTable of={A} on={(A) => own.set({ A })} min={-6} max={6} />
          </p>
          <div className="areas" role="img" aria-label="The areas for whole vectors with coordinates up to 3">
            {YS.flatMap((y) =>
              XS.map((x) => {
                const v = area(A, x, y);
                return (
                  <span key={`${x},${y}`} data-least={((x || y) && Math.abs(v) === value) || undefined} data-origin={(!x && !y) || undefined}>
                    {signed(v)}
                  </span>
                );
              }),
            )}
          </div>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p>{say("Each number is the area for *v* and its image, with a sign. The place of the number is *v* = (*x*, *y*), with (0, 0) in the middle of the lowest row. For −*v* the area is the same.")}</p>
          <p>
            Characteristic polynomial: <i>t</i>²{t !== 0 && <> {t > 0 ? "−" : "+"} {Math.abs(t) !== 1 && Math.abs(t)}<i>t</i></>}
            {d !== 0 && ` ${d > 0 ? "+" : "−"} ${Math.abs(d)}`}
          </p>
          <p className="big">{value ? `The smallest size is ${value}${sure ? "" : ", as far as we have looked"}.` : "The area 0 occurs."}</p>
          <p>
            {many
              ? "This matrix is similar only to itself."
              : value
                ? sure
                  ? `A matrix with another smallest size is not similar to yours over the integers, even if it has the same polynomial. ${value === 1 ? "But every matrix with the same polynomial and the smallest size 1 is similar to yours: where the area is 1 or −1, a vector and its image are a basis over the integers, and in it both matrices look the same." : "If polynomial and size agree, this test alone does not decide."}`
                  : "We have tried the coordinates up to 40. A vector further out could give less."
                : "There is an eigenvector with whole coordinates. Then this smallest size says nothing more about the matrix."}
          </p>
        </div>
      </div>
    </>
  );
}
