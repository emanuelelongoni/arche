"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { q } from "../lin-shared/exact";
import { Combination, whole } from "../lin-shared/parts";
import { powersOf, rows, total, value } from "./differences";
import "./difference-table.css";

const GIVEN = [
  { name: "squares", v: [0, 1, 4, 9] },
  { name: "cubes", v: [0, 1, 8, 27] },
  { name: "powers of 2", v: [1, 2, 4, 8] },
  { name: "always 7", v: [7, 7, 7, 7] },
];
const Over = ({ k }: { k: number }) => (
  <span className="binom">
    <span>x</span>
    <span>{k}</span>
  </span>
);

/** Four values of the reader's own: the table of their differences, the polynomial that has these values, and the sum of its first hundred. */
export default function DifferenceTable() {
  const [v, set] = useState(GIVEN[1].v);
  const table = rows(v);
  const c = table.map((r) => r[0]);
  const x = [undefined, <i key={1}>x</i>, <i key={2}>x²</i>, <i key={3}>x³</i>];
  const plain = powersOf(c);
  const next = value(c, 4);
  const at = GIVEN.findIndex((g) => g.v.join() === v.join());
  return (
    <>
      <p>Choose the values at 0, 1, 2 and 3, and pull at them. Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={at} on={(i) => set(GIVEN[i].v)} label="Values to begin with" />
      <div className="duo">
        <div className="diffs">
          {table.map((r, k) => (
            <div key={k} style={{ "--in": k } as React.CSSProperties}>
              {r.map((n, i) => (k ? <span key={i} data-edge={!i || undefined}>{signed(n)}</span> : <span key={i} data-edge={!i || undefined}><Scrub value={n} min={-30} max={30} label={`The value at ${i}`} on={(to) => set(v.map((o, j) => (j === i ? to : o)))} /></span>))}
            </div>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="lab">The left edge gives the name</p>
          <p className="big">
            <i>p</i> = <Combination of={c.map((n, k) => ({ c: q(n), v: <Over k={k} /> }))} />
          </p>
          <p>
            In the powers of <i>x</i> the same polynomial is <Combination of={plain.map((n, k) => ({ c: n, v: x[k] })).reverse()} />. {at === 2 ? "Its next value is 15, and not 16. The table knows the four values, and not what you meant by them." : `Its next value, at 4, is ${signed(next)}.`}
          </p>
          <p>
            And without adding a hundred numbers: <i>p</i>(0) + <i>p</i>(1) + … + <i>p</i>(99) = {whole(total(c, 100))}. For this each number of the name moved one place on, and 100 was put in.
          </p>
        </div>
      </div>
    </>
  );
}
