"use client";

import { useState } from "react";
import { Rings, Tap, Written, count } from "./draw";
import { cycles, factorial, on, round, type Perm } from "./perm";

const MOST = 8;

/** People come in and sit down at round tables. The reader chooses the places. Each person is sent to the one on the left. */
export default function Tables() {
  const [p, put] = useState<Perm>([1, 0, 2]);
  const m = p.length;
  const mean = p.reduce((t, _, i) => t + 1 / (i + 1), 0);
  const tables = cycles(p).length;
  /** The new person sits down directly to the left of x: x is sent to the new one, and the new one to where x was sent. */
  const sit = (x: number) => put([...p.map((y, i) => (i === x ? m : y)), p[x]]);
  const leave = () => put(p.map((y) => (y === m - 1 ? p[m - 1] : y)).slice(0, m - 1));
  const full = m === MOST;
  return (
    <>
      <p>
        {full ? "Eight people sit. Send them away again, the last one first." : `Number ${m + 1} comes in. Press a small dot, to the left of somebody who sits there, or let a new table begin.`}
      </p>
      <div className="duo">
        <Rings
          p={p}
          H={270}
          gap={84}
          names={(x) => x + 1}
          label="The tables"
          inner={(g) =>
            full
              ? null
              : g.points.map((x, i) => {
                  const k = g.points.length;
                  const [cx, cy] = k > 1 ? on({ ...g, points: g.points.flatMap((y) => [y, y]) }, 2 * i + 1) : [round(g.x + 34), g.y];
                  return (
                    <Tap key={x} x={cx} y={cy} r={19} label={`To the left of ${x + 1}`} on={() => sit(x)}>
                      <circle r={8} className="spot spot--other" />
                    </Tap>
                  );
                })
          }
        />
        <div className="duo__say" aria-live="polite" style={{ "--say": "14.5em" } as React.CSSProperties}>
          <p className="big">
            {count(tables, "table")}: <Written p={p} first={1} fixed />
          </p>
          <p>
            {count(m, "person", "people")} can come to sit in {p.map((_, i) => i + 1).join(" · ")} = {factorial(m)} ways, and this is one of them. {!full && `Number ${m + 1} has ${m + 1} possibilities, and one of them is a new table.`}
          </p>
          <p>
            On average {m === 1 ? "there is" : "there are"} {p.map((_, i) => (i ? `1/${i + 1}` : "1")).join(" + ")} {m > 1 && (Math.abs(mean * 1000 - Math.round(mean * 1000)) < 1e-9 ? `= ${+mean.toFixed(3)}` : `≈ ${mean.toFixed(2)}`)} {m === 1 ? "table" : "tables"}.
          </p>
          <p className="hands__acts">
            <button type="button" className="btn btn--primary" disabled={full} onClick={() => put([...p, m])}>
              A new table
            </button>
            <button type="button" className="btn" disabled={m === 1} onClick={leave}>
              The last one leaves
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
