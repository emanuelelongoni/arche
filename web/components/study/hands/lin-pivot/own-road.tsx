"use client";

import { useState } from "react";
import { Choose, Scrub, kept } from "../kit";
import { QQ, q, type Q } from "../lin-shared/exact";
import { OwnTable, Ratio, Table, Vector } from "../lin-shared/parts";
import { end, exact, exchange, plus, same, small, times, type M } from "./road";
import "./pivot.css";

const GIVEN = [
  { name: "the matrix of the text", a: [[1, 2, 3], [3, 4, 5]] },
  { name: "a gap", a: [[1, 2, 3], [2, 4, 7]] },
  { name: "rank 1", a: [[2, 4, 6], [3, 6, 9]] },
  { name: "0 in front", a: [[0, 2, 1], [0, 1, 1]] },
];
const own = kept<{ a: number[][]; now: M; steps: number }>({ a: GIVEN[0].a, now: exact(GIVEN[0].a), steps: 0 });
const begin = (a: number[][]) => own.set({ a, now: exact(a), steps: 0 });
const table = (a: M) => <Table of={a.map((r) => r.map((v, j) => <Ratio key={j} v={v} />))} />;

/** The reader's own steps on two rows, beside the reduced matrix to which every road leads. */
function Road() {
  const { a, now, steps } = own.use();
  const [[n, d], number] = useState([-3, 1]);
  const c: Q = q(n, d);
  const { R } = end(now);
  const there = same(now, R);
  const step = (to: M) => small(to) && own.set({ now: to, steps: steps + 1 });
  const by = <Ratio v={c} />;
  return (
    <>
      <p>Take a matrix, and then your own steps. Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a.join(";") === a.join(";"))} on={(i) => begin(GIVEN[i].a)} label="A matrix to begin with" />
      <div className="factors factors--road">
        <OwnTable of={a} on={begin} />
        <span>→</span>
        {table(now)}
        <span>→ … →</span>
        <span className="factors__end">{table(R)}</span>
      </div>
      <p>
        With the number <Scrub value={n} min={-12} max={12} px={16} label="The number, above" on={(v) => number([v, d])} /> / <Scrub value={d} min={1} max={12} px={16} label="The number, below" on={(v) => number([n, v])} />
      </p>
      <div className="steps" role="group" aria-label="Steps">
        <button type="button" onClick={() => step(plus(now, 0, 1, c))}>
          add {by} · row 1 to row 2
        </button>
        <button type="button" onClick={() => step(plus(now, 1, 0, c))}>
          add {by} · row 2 to row 1
        </button>
        <button type="button" disabled={!n} onClick={() => step(times(now, 0, c))}>
          row 1 times {by}
        </button>
        <button type="button" disabled={!n} onClick={() => step(times(now, 1, c))}>
          row 2 times {by}
        </button>
        <button type="button" onClick={() => step(exchange(now))}>
          exchange the rows
        </button>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
        <p className="big">{there ? (steps ? `You are there, after ${steps} ${steps === 1 ? "step" : "steps"}.` : "This one is reduced already.") : steps ? `${steps} ${steps === 1 ? "step" : "steps"} so far, and the end has not moved.` : "On the right is the end of every road."}</p>
        <p>
          {there ? "Another road? It may be longer or shorter, and it ends here, too." : "Take any steps you like, also useless ones. The middle matrix changes, and the one on the right does not."}{" "}
          {steps > 0 && (
            <button type="button" className="drill__link" onClick={() => begin(a)}>
              Begin again
            </button>
          )}
        </p>
      </div>
    </>
  );
}

/** A combination of the rows of the reduced matrix: where does it begin, and what stands in the pivot columns? */
function Combine() {
  const { now } = own.use();
  const [c, set] = useState([0, 5]);
  const { R, pivots } = end(now);
  const v = R[0].map((_, j) => QQ.add(QQ.mul(q(c[0]), R[0][j]), QQ.mul(q(c[1]), R[1][j])));
  const first = v.findIndex(([n]) => n);
  const rows = pivots.length;
  const at = pivots.map((p) => p + 1);
  return (
    <>
      <p>Your reduced matrix is still here. Combine its rows.</p>
      <div className="factors">
        {table(R)}
        <span>
          <Scrub value={c[0]} min={-9} max={9} px={18} label="Times the first row" on={(n) => set([n, c[1]])} /> · row 1 + <Scrub value={c[1]} min={-9} max={9} px={18} label="Times the second row" on={(n) => set([c[0], n])} /> · row 2 =
        </span>
        <span className="big">
          <Vector v={v} />
        </span>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{first < 0 ? "This is 0, and it begins nowhere." : `It begins at place ${first + 1}.`}</p>
        <p>
          {rows === 0
            ? "All rows are 0. There is no pivot, and nothing but 0 can be combined."
            : `The ${rows === 1 ? "pivot stands in column" : "pivots stand in the columns"} ${at.join(" and ")}. No combination other than 0 begins elsewhere. And in ${rows === 1 ? "this column" : "these columns"} one reads the ${rows === 1 ? "number" : "numbers"} with which you took the ${rows === 1 ? "first row" : "rows"}: ${pivots.map((p) => (v[p][0] < 0 ? `−${-v[p][0]}` : v[p][0])).join(" and ")}.`}
          {rows === 1 && " The second row is 0 and changes nothing."}
        </p>
      </div>
    </>
  );
}

/** Two rows of the reader's own: a `road` of steps to the reduced matrix, and what one can `combine` from it. */
export default function OwnRoad({ show = "road" }: { show?: "road" | "combine" }) {
  return show === "combine" ? <Combine /> : <Road />;
}
