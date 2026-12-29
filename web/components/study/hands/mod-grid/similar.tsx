"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub, signed } from "../kit";
import { carrier, degree, minorDivisors, product, type Matrix } from "./polynomials";
import { Polynomial, Table } from "./parts";

const GIVEN: { name: string; a: Matrix }[] = [
  { name: "1 to 9", a: [[1, 2, 3], [4, 5, 6], [7, 8, 9]] },
  { name: "one chain", a: [[0, 1, 0], [0, 0, 1], [0, 0, 0]] },
  { name: "2, 2, 3", a: [[2, 0, 0], [0, 2, 0], [0, 0, 3]] },
  { name: "all ones", a: [[1, 1, 1], [1, 1, 1], [1, 1, 1]] },
];

/** The reader's own matrix, the divisors of the minors of tI − A, and a matrix that carries it to its transpose. */
export default function Similar() {
  const [a, put] = useState<Matrix>(GIVEN[0].a);
  const [d1, d2, d3] = minorDivisors(a);
  const s = carrier(a);
  return (
    <>
      <p>Pull the entries of A. Below stands a whole matrix S with an inverse over the fractions, such that SA = AᵀS.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a.flat().join() === a.flat().join())} on={(i) => put(GIVEN[i].a)} label="A matrix to begin with" />
      <div className="duo duo--even">
        <div>
          <p>
            <i>A</i> = <Table label="The matrix A" rows={a.map((r, i) => r.map((v, j) => <Scrub key={j} value={v} min={-9} max={9} label={`Row ${i + 1}, column ${j + 1}`} on={(n) => put(a.map((q, k) => q.map((u, l) => (k === i && l === j ? n : u))))} />))} />
          </p>
          <p>
            <i>S</i> = <Table label="The matrix S" rows={s.map((r) => r.map(signed))} />
          </p>
          <p>
            <i>SA</i> = <Table label="The product SA" rows={product(s, a).map((r) => r.map((v) => signed(v || 0)))} />
          </p>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as CSSProperties}>
          <p>
            <i>S</i> is symmetric, and so is <i>SA</i>. This says that <i>SA</i> = <i>A</i>ᵀ<i>S</i>.
          </p>
          <p className="lab">
            The greatest common divisors of the minors of <i>tI</i> − <i>A</i>, and of <i>tI</i> − <i>A</i>ᵀ:
          </p>
          {[d1, d2, d3].map((p, i) => (
            <p key={i} className="mg-eq">
              size {i + 1}: <Polynomial p={p} x="t" />
            </p>
          ))}
          <p>
            {degree(d2) === 0
              ? "The first two are 1. So every matrix with this characteristic polynomial and with 1 at size 2 is similar to yours."
              : degree(d1) === 1
                ? "Your matrix is a multiple of the identity matrix. It is similar only to itself."
                : "Here the characteristic polynomial, at size 3, is not enough. There are matrices with the same one that are not similar to yours."}
          </p>
        </div>
      </div>
    </>
  );
}
