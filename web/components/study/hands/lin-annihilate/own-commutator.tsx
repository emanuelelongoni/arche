"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { mod } from "../lin-shared/exact";
import { OwnTable, Table, whole } from "../lin-shared/parts";
import { minus, nothing, product } from "./rules";
import "../lin-invariant/invariant.css";

/** Two matrices of the reader's own and AB − BA, with whole numbers or modulo 2: can it be the identity? */
export default function OwnCommutator() {
  const [a, setA] = useState([[0, 1], [0, 0]]);
  const [b, setB] = useState([[1, 0], [1, 0]]);
  const [p, over] = useState(0);
  const c = minus(product(a, b, p), product(b, a, p), p);
  const is = !c[0][1] && !c[1][0] && c[0][0] === 1 && c[1][1] === 1;
  const pick = (i: number) => {
    over(i ? 2 : 0);
    if (i) [setA, setB].forEach((f) => f((m) => m.map((r) => r.map((v) => mod(v, 2)))));
  };
  const own = (name: string, m: number[][], on: (m: number[][]) => void) => (
    <span className="named">
      <i>{name}</i> = <OwnTable of={m} on={on} min={p ? 0 : -5} max={p ? 1 : 5} name={(i, j) => `${name}, row ${i + 1}, column ${j + 1}`} />
    </span>
  );
  return (
    <>
      <Choose names={["whole numbers", "remainders by 2"]} at={p ? 1 : 0} on={pick} label="The numbers" />
      <div className="named__row">
        {own("A", a, setA)}
        {own("B", b, setB)}
        <span className="named">
          <i>AB</i> − <i>BA</i> = <Table of={c.map((r) => r.map(whole))} />
        </span>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{is ? "This is the identity." : nothing(c) ? "The two commute." : "This is not the identity."}</p>
        <p>
          {p
            ? is
              ? "The diagonal adds up to 1 + 1, and modulo 2 this is 0. So the trace does not forbid it."
              : "The diagonal adds up to 0 again. But modulo 2 the identity does so too. Can you reach it?"
            : `On the diagonal stand ${whole(c[0][0])} and ${whole(c[1][1])}, and together they are 0. For the identity they would be 1 and 1. Nothing that you choose changes this.`}
        </p>
      </div>
    </>
  );
}
