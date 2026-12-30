"use client";

import { useState } from "react";
import { Scrub, signed } from "../kit";
import { det3, minors, PAIRS } from "./wedge";
import "./wedge.css";

const NAME = ["12", "13", "23"];

/** A matrix with three rows, and the matrix of its nine minors. */
export default function Minors() {
  const [A, put] = useState([[1, 1, 0], [0, 1, 1], [0, 0, 1]]);
  const [at, choose] = useState<[number, number]>([0, 2]);
  const M = minors(A);
  const [r, c] = [PAIRS[at[0]], PAIRS[at[1]]];
  const q = [A[r[0]][c[0]], A[r[1]][c[1]], A[r[0]][c[1]], A[r[1]][c[0]]].map((x) => (x < 0 ? `(${signed(x)})` : `${x}`));
  return (
    <>
      <div className="lw-row">
        <div>
          <i>A</i> =
          <span className="lw-mat">
            {A.flatMap((row, i) => row.map((v, j) => (
              <span key={`${i}${j}`} data-on={(r.includes(i as never) && c.includes(j as never)) || undefined}>
                <Scrub value={v} min={-5} max={5} label={`Row ${i + 1}, column ${j + 1} of A`} on={(n) => put(A.map((x, k) => (k === i ? x.map((y, l) => (l === j ? n : y)) : x)))} />
              </span>
            )))}
          </span>
        </div>
        <div>
          minors =
          <span className="lw-mat" role="group" aria-label="The nine minors">
            {M.flatMap((row, i) => row.map((v, j) => (
              <button key={`${i}${j}`} type="button" aria-pressed={at[0] === i && at[1] === j} aria-label={`Rows ${NAME[i]}, columns ${NAME[j]}: ${signed(v)}`} onClick={() => choose([i, j])}>{signed(v)}</button>
            )))}
          </span>
        </div>
      </div>
      <div aria-live="polite">
        <p>Rows {NAME[at[0]]}, columns {NAME[at[1]]}: {q[0]} · {q[1]} − {q[2]} · {q[3]} = {signed(M[at[0]][at[1]])}</p>
        <p>The determinant of <i>A</i> is {signed(det3(A))}, and that of the matrix of the minors is {signed(det3(M))}.</p>
      </div>
      <p>Press a minor on the right. Pull a number on the left.</p>
    </>
  );
}
