"use client";

import { useState } from "react";
import { Scrub, kept, signed } from "../kit";
import { q } from "../lin-shared/exact";
import { Combination, OwnTable, Table, whole } from "../lin-shared/parts";
import { product, reduced } from "./rules";
import "../lin-invariant/invariant.css";

const own = kept({ a: [[2, 1], [-1, 3]] });
const table = (m: number[][]) => <Table of={m.map((r) => r.map(whole))} />;

/** The reader's own matrix in its own polynomial; with `use` its inverse and its powers. */
export default function OwnZeros({ show = "zeros" }: { show?: "zeros" | "use" }) {
  const { a } = own.use();
  const [m, to] = useState(6);
  const [s, d] = [a[0][0] + a[1][1], a[0][0] * a[1][1] - a[0][1] * a[1][0]];
  const [p, r] = reduced(s, -d, m);
  const A = <i>A</i>;
  if (show === "use")
    return (
      <>
        <div className="named__row">
          <span className="named">
            {A} = <OwnTable of={a} on={(x) => own.set({ a: x })} min={-5} max={5} />
          </span>
          <span>
            satisfies <i>A</i>
            <sup>2</sup> = <Combination of={[{ c: q(s), v: A }, { c: q(-d), v: <i>I</i> }]} />
          </span>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
          <p>
            {d ? (
              <>
                Its inverse is <Combination of={[{ c: q(-1, d), v: A }, { c: q(s, d), v: <i>I</i> }]} />.
              </>
            ) : (
              <>
                There is no number before <i>I</i>, since the determinant is 0. So the equation gives no inverse, and there is none.
              </>
            )}
          </p>
          <p>
            {A}
            <sup>
              <Scrub value={m} min={2} max={12} px={18} label="The power of A" on={to} />
            </sup>{" "}
            = {whole(p)}&thinsp;{A} {r < 0 ? "−" : "+"} {whole(Math.abs(r))}&thinsp;<i>I</i>
          </p>
          <p className="product">= {table(a.map((x, i) => x.map((v, j) => p * v + (i === j ? r : 0) || 0)))}</p>
          <p>Two numbers are enough for every power, and no matrix had to be multiplied.</p>
        </div>
      </>
    );
  return (
    <>
      <div className="named__row">
        <span className="named">
          {A} = <OwnTable of={a} on={(x) => own.set({ a: x })} min={-5} max={5} />
        </span>
        <span>
          <i>s</i> = {signed(s)}, <i>d</i> = {signed(d)}
        </span>
      </div>
      <div className="named__row">
        {table(product(a, a, 0))}
        <span>−</span>
        {table(a.map((x) => x.map((v) => s * v || 0)))}
        <span>+</span>
        {table([[d, 0], [0, d]])}
        <span>=</span>
        {table([[0, 0], [0, 0]])}
      </div>
    </>
  );
}
