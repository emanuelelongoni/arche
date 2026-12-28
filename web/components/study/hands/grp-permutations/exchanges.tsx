"use client";

import { useState } from "react";
import { kept } from "../kit";
import { Rings, Tap, Written, count } from "./draw";
import { cycles, exchanged, inversions, upTo, type Perm } from "./perm";

const N = 8;
/** Two exchanges to begin with: the places 1 and 5, and then 1 and 3. */
const BEGUN = { p: exchanged(exchanged(upTo(N), 0, 4), 0, 2), m: 2, last: [0, 2, -1, -1] as [number, number, number, number] };
/** The reader's row of books: `p` says which book stands in each place, and `m` how many exchanges were made. */
const row = kept<{ p: Perm; m: number; last: [number, number, number, number] | null }>(BEGUN);
const parity = (n: number) => (n % 2 ? "odd" : "even");

/** Exchanges in a row of books, watched in two ways: by the circles of arrows, or by the pairs in the wrong order. */
export default function Exchanges({ show = "circles" }: { show?: "circles" | "crossings" }) {
  const { p, m, last } = row.use();
  const [held, hold] = useState<number | null>(null);
  const circles = show === "circles";
  const cross = inversions(p).length;
  const c = cycles(p).length;
  const press = (x: number) => {
    if (held === null) return hold(x);
    if (held !== x) {
      const q = exchanged(p, held, x);
      const [a, b] = held < x ? [held, x] : [x, held];
      row.set({ p: q, m: m + 1, last: [a, b, cycles(q).length - c, inversions(q).length - cross] });
    }
    hold(null);
  };
  const look = (x: number) => (held === x ? "spot--other" : held === null && last && (last[0] === x || last[1] === x) ? "spot--on" : "");
  const place = (i: number) => 38 + i * 55;
  return (
    <>
      <p>
        {circles ? "Eight books in a row. Press two of them, and they exchange their places." : "Your row of books again. Each place above is joined to the number of its book below. Press two places to exchange their books."}
      </p>
      <div className="duo">
        <div>
          <svg viewBox={`0 0 460 ${circles ? 96 : 230}`} className="art art--square rings" role="group" aria-label={`The books in the places 1 to 8: ${p.map((x) => x + 1).join(", ")}`}>
            {!circles && p.map((b, i) => <path key={i} className={look(i) ? "pway pway--other" : "pway"} d={`M${place(i)} 56L${place(b)} 196`} />)}
            {!circles &&
              p.map((_, b) => (
                <text key={b} x={place(b)} y={222}>
                  {b + 1}
                </text>
              ))}
            {p.map((b, i) => (
              <Tap key={i} x={place(i)} y={34} label={`Place ${i + 1}, with book ${b + 1}`} pressed={held === i} on={() => press(i)}>
                <rect x={-20} y={-26 + b} width={40} height={52 - b} rx={5} className={`spot ${look(i)}`} />
                <text y={8}>{b + 1}</text>
              </Tap>
            ))}
            {circles &&
              p.map((_, i) => (
                <text key={i} x={place(i)} y={86} className="small">
                  {i + 1}
                </text>
              ))}
          </svg>
          {circles && <Rings p={p} H={210} names={(x) => x + 1} look={look} label="Arrows from each place to the number of its book" />}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            {!last ? (circles ? "Nothing is exchanged yet: eight circles." : "Nothing is exchanged yet, and no two lines cross.") : circles ? (last[2] > 0 ? "They lay on one circle. It is cut in two." : "They lay on two circles. Now these are one.") : `${count(Math.abs(last[3]), "crossing")} ${last[3] > 0 ? "more" : "fewer"}, an odd number.`}
          </p>
          <p>
            {circles ? (
              <>
                Exchanges: {m}. Circles: {c}. And {N} − {c} = {N - c} is {parity(N - c)}, like {m}.
              </>
            ) : (
              <>
                Exchanges: {m}. Crossings: {cross}. Both are {parity(m)}.
              </>
            )}
          </p>
          <p>
            {m > 0 && c === N ? `Everything is back, after ${m}. Try to be back after an odd number.` : circles ? <>The arrows lead from each place to the number of its book{c < N ? <>: <Written p={p} first={1} /></> : ", and here each to itself"}. {m > N - c && `With ${N - c} well-chosen exchanges one could have made it too.`}</> : last ? `The places ${last[0] + 1} and ${last[1] + 1} are ${last[1] - last[0] === 1 ? "neighbours, so one crossing came or went." : `${last[1] - last[0]} apart, so 2 · ${last[1] - last[0]} − 1 = ${2 * (last[1] - last[0]) - 1} exchanges of neighbours would do the same.`}` : "Exchange two neighbours first, and then two that are far apart."}
          </p>
          <p className="hands__acts">
            <button type="button" className="btn" onClick={() => row.set({ p: upTo(N), m: 0, last: null })}>
              Begin again
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
