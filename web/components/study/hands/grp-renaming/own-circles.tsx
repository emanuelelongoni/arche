"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { exchanges, isEven, shapes, sum, unnoticed } from "./circles";
import "./renaming.css";

const FROM: [string, number[]][] = [
  ["Seven", [7]],
  ["Five", [5]],
  ["Two look on", [7, 1, 1]],
  ["Two circles", [7, 3]],
];
const MOST = 14;
const many = (n: number, one: string, more: string) => `${n === 1 ? "one" : n} ${n === 1 ? one : more}`;
const big = (n: number) => String(n).replace(/\B(?=(\d{3})+$)/g, "\u2009");

/** The reader chooses circles; the page turns them round, counts the exchanges, and says what goes unnoticed. */
export default function OwnCircles() {
  const [l, set] = useState(FROM[0][1]);
  const n = sum(l);
  const free = unnoticed(l);
  const e = exchanges(l);
  const even = isEven(l);
  const r = l.map((k) => (k === 1 ? 0 : 13 + 4.6 * k));
  const wide = sum(r.map((x) => 2 * x + 34));
  const s = Math.min(2.2, 460 / wide, 100 / (Math.max(...r) + 6));
  let left = (480 / s - wide) / 2;
  const cx = r.map((x) => ((left += 2 * x + 34), left - x - 17));
  const at = (c: number, i: number) => {
    const a = (2 * Math.PI * i) / l[c];
    return [Math.round((cx[c] + r[c] * Math.sin(a)) * 100) / 100, Math.round((110 / s - r[c] * Math.cos(a)) * 100) / 100];
  };
  const lookers = !!free && "two" in free && l[free.two[0]] === 1;
  // The two onlookers change places only where the circles alone take an odd number of exchanges.
  const mend = lookers && e % 2 === 1;
  const alike = free && "two" in free ? l.filter((k) => k === l[free.two[0]]).length : 0;
  const why = !free
    ? "All lengths are odd and different, so nothing odd goes unnoticed."
    : "one" in free
      ? `The circle of ${l[free.one]} has even length. Turned by one seat it looks the same, and this is odd.`
      : lookers
        ? `${alike === 2 ? "Two look on. They" : `${alike} look on. Two of them`} can change places, and nobody in a circle notices.`
        : `${alike === 2 ? `Two circles have the length ${l[free.two[0]]}. They` : `${alike} circles have the length ${l[free.two[0]]}. Two of them`} can change places, point by point as one goes round, and this is odd.`;
  const all = shapes(l);
  const round = n < 2 ? "" : mend ? `The circles take ${many(e, "exchange", "exchanges")}. The two onlookers that are joined in the drawing change places too, and that makes ${e + 1} exchanges, an even number.` : free ? `To turn everything round takes ${many(e, "exchange", "exchanges")}. ${e % 2 ? "This is odd, but it can be repaired." : "This is even already."}` : `To turn everything round takes ${many(e, "exchange", "exchanges")}, and any other way has the same sign. So an even renaming ${e % 2 ? "cannot do it" : "does it"}.`;
  const change = (i: number, k: number) => set(l.map((x, j) => (j === i ? k : x)));
  return (
    <>
      <Choose names={FROM.map((f) => f[0])} at={FROM.findIndex((f) => f[1].join() === l.join())} on={(i) => set(FROM[i][1])} label="Which circles" />
      <div className="duo">
        <svg viewBox="0 0 480 220" className="art renames" role="img" aria-label={`Circles of ${l.join(", ")} points, with the exchanges that turn them round`}>
          <g transform={`scale(${s})`}>
            {l.map((k, c) => (
              <g key={c}>
                {k > 1 && <circle cx={cx[c]} cy={110 / s} r={r[c]} className="arc" />}
                {Array.from({ length: Math.max(0, Math.ceil(k / 2) - 1) }, (_, i) => {
                  const [a, b] = [at(c, i + 1), at(c, k - i - 1)];
                  return <line key={i} x1={a[0]} y1={a[1]} x2={b[0]} y2={b[1]} className="swap" />;
                })}
                {Array.from({ length: k }, (_, i) => {
                  const [x, y] = at(c, i);
                  return <circle key={i} cx={x} cy={y} r={7.5 / s} className={k === 1 ? "place" : "place place--left"} />;
                })}
              </g>
            ))}
            {/* this way runs above all circles, so that it touches no other point */}
            {mend && free && "two" in free && <path d={`M${cx[free.two[0]]} ${99 / s}V${6 / s}H${cx[free.two[1]]}V${99 / s}`} className="swap" />}
          </g>
        </svg>
        <div>
          <p>
            Circles of{" "}
            {l.map((k, i) => (
              <span key={i}>
                {i > 0 && ", "}
                <Scrub value={k} min={1} max={Math.min(9, MOST - n + k)} label={`Length of circle ${i + 1}`} on={(v) => change(i, v)} />
              </span>
            ))}
            , where 1 is somebody who looks on.
          </p>
          <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
            {n < 2 ? (
              <p>One point alone. There is nothing to rename.</p>
            ) : (
              <>
                <p>{why}</p>
                <p>{round}</p>
                <p>
                  {!even
                    ? "The permutation itself is odd, so it does not lie in the group of the even ones. The question about even renamings makes sense all the same."
                    : `The ${big(all)} ${all === 1 ? "permutation" : "permutations"} of this shape ${free ? `${all === 1 ? "forms" : "form"} one class under even renamings.` : `fall into two classes of ${big(all / 2)}.`}`}
                </p>
              </>
            )}
          </div>
          <p className="hands__acts">
            <button type="button" className="btn" disabled={l.length > 4 || n >= MOST} onClick={() => set([...l, 1])}>
              One more
            </button>
            <button type="button" className="btn" disabled={l.length < 2} onClick={() => set(l.slice(0, -1))}>
              One fewer
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
