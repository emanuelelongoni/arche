"use client";

import { Choose, kept, signed } from "../kit";
import { OwnTable, Ratio, Table } from "../lin-shared/parts";
import { ORDERS, lu, minors } from "./lu";
import "./pivot.css";

const GIVEN = [
  { name: "the first example", a: [[2, 1, 1], [4, 3, 3], [8, 7, 9]] },
  { name: "a pivot turns 0", a: [[1, 2, 1], [2, 4, 3], [1, 1, 1]] },
  { name: "0 at the top", a: [[0, 1, 2], [1, 0, 1], [2, 1, 0]] },
  { name: "not invertible", a: [[1, 2, 3], [4, 5, 6], [7, 8, 9]] },
];
const own = kept({ a: GIVEN[0].a, order: 0 });
const WHERE = ["first", "second", "third"];

/** A matrix of the reader's own and its two factors, or the place where the elimination stops; with `orders` for all six orders of its rows. */
export default function OwnLu({ show = "factors" }: { show?: "factors" | "orders" }) {
  const { a, order } = own.use();
  const p = show === "orders" ? order : 0;
  const b = ORDERS[p].map((i) => a[i]);
  const { L, U, stop } = lu(b);
  const m = minors(b);
  const D = m[2];
  const good = ORDERS.map((o) => lu(o.map((i) => a[i])).stop === undefined);
  const table = (x: typeof L) => <Table of={x.map((r) => r.map((v, j) => <Ratio key={j} v={v} />))} />;
  return (
    <>
      <p>{show === "orders" ? "Your matrix is still here. Choose another order of its rows. Or begin with" : "Pull at the entries. Or begin with"}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a.join(";") === a.join(";"))} on={(i) => own.set({ a: GIVEN[i].a })} label="A matrix to begin with" />
      {show === "orders" && (
        <div className="steps" role="group" aria-label="The order of the rows">
          {ORDERS.map((o, i) => (
            <button key={i} type="button" aria-pressed={i === p} onClick={() => own.set({ order: i })}>
              {o.map((x) => x + 1).join(", ")}
              {good[i] ? " ✓" : ""}
            </button>
          ))}
        </div>
      )}
      <div className="factors">
        {show === "orders" ? <Table of={b.map((r) => r.map(signed))} /> : <OwnTable of={a} on={(to) => own.set({ a: to })} />}
        {stop === undefined ? (
          <>
            <span>=</span>
            {table(L)}
            {table(U)}
          </>
        ) : (
          <>
            <span>→</span>
            {table(U)}
          </>
        )}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">{stop === undefined ? "Here are the two factors." : `It stops at the ${WHERE[stop]} pivot: it is 0.`}</p>
        <p>
          The corner blocks have the determinants {m.map(signed).join(", ")}.{" "}
          {!D
            ? stop === undefined
              ? "The matrix is not invertible, so the test does not speak of it. It has factors all the same."
              : "The matrix is not invertible, so the test does not speak of it."
            : stop === undefined
              ? "None of them is 0. Each pivot is one of them divided by the one before."
              : `The ${m.findIndex((x) => !x) ? "second" : "first"} is 0. So there are no factors, whatever one tries.`}
        </p>
        {show === "orders" ? (
          <p>{D ? `${good.filter(Boolean).length} of the 6 orders work (✓). For an invertible matrix there is always one.` : "For a matrix that is not invertible our proof does not promise an order that works."}</p>
        ) : (
          stop !== undefined && D !== 0 && <p>And yet the matrix is invertible.</p>
        )}
      </div>
    </>
  );
}
