"use client";

import { useState } from "react";
import { q } from "../lin-shared/exact";
import { OwnTable, Table, whole } from "../lin-shared/parts";
import { Polynomial } from "../lin-shared/written";
import { det, product, scalar, trace } from "./plane";
import "./invariant.css";

/** Two matrices of the reader's own, and their products in both orders. */
export default function OwnProducts() {
  const [a, setA] = useState([[1, 2], [0, 1]]);
  const [b, setB] = useState([[1, 0], [3, 1]]);
  const [ab, ba] = [product(a, b), product(b, a)];
  const [s, d] = [trace(ab), det(ab)];
  const equal = ab.join(";") === ba.join(";");
  const box = (name: string, x: React.ReactNode) => (
    <span className="named">
      <i>{name}</i> = {x}
    </span>
  );
  return (
    <>
      <div className="named__row">
        {box("A", <OwnTable of={a} on={setA} min={-5} max={5} name={(i, j) => `A, row ${i + 1}, column ${j + 1}`} />)}
        {box("B", <OwnTable of={b} on={setB} min={-5} max={5} name={(i, j) => `B, row ${i + 1}, column ${j + 1}`} />)}
        {box("AB", <Table of={ab.map((r) => r.map(whole))} />)}
        {box("BA", <Table of={ba.map((r) => r.map(whole))} />)}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">
          Both have <Polynomial of={[q(d), q(-s), q(1)]} />.
        </p>
        <p>
          The trace is {whole(s)} and the determinant is {whole(d)}, for {equal ? "the two are even equal" : "the one product as for the other"}.
        </p>
        <p>
          {equal
            ? "Change an entry: in general the order matters."
            : scalar(ab) || scalar(ba)
              ? `But they are not one operator in two bases: ${scalar(ab) ? "AB" : "BA"} multiplies every vector by ${whole((scalar(ab) ? ab : ba)[0][0])}, and the other one does not.`
              : "And here they are one operator in two bases. Can you find a pair for which this is not so?"}
        </p>
      </div>
    </>
  );
}
