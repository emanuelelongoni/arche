"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { add, shorter, spin, type P2 } from "./plane";
import "./centres.css";

const ORDERS = [3, 4, 5, 6, 7, 8, 12];

/** The images of a shortest arrow under the turns of one order, and an arrow that two of them give. */
export default function Arrows() {
  const [i, go] = useState(1);
  const [deep, dive] = useState(0);
  const m = ORDERS[i];
  const s = shorter(m);
  const now = s ? s.length ** deep : 1;
  // Begin upright. The sum of the arrows 0 and 2 points along the arrow 1, a difference points to the side.
  let begin: P2 = [0, 128];
  for (let k = 0; k < deep; k++) {
    const [u, v] = [begin, spin(begin, 360 / m)];
    begin = s?.how === "sum" ? add(u, spin(v, 360 / m)) : add(v, u, -1);
  }
  const fan = Array.from({ length: m }, (_, k) => spin(begin, (360 * k) / m));
  const [u, w] = s?.how === "sum" ? [fan[0], fan[2]] : [fan[0], fan[1]];
  const made = s?.how === "sum" ? add(u, w) : add(w, u, -1);
  // Everything must fit, and short arrows must not disappear under the point in the middle.
  const scale = Math.max(40 / Math.hypot(...begin), Math.min(1, 132 / Math.hypot(...made)));
  const put = ([x, y]: P2) => `${(150 + scale * x).toFixed(1)} ${(150 - scale * y).toFixed(1)}`;
  return (
    <>
      <Choose names={ORDERS.map((x) => `Order ${x}`)} at={i} on={(j) => (go(j), dive(0))} label="Order of the turn" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square star-arrows" role="img" aria-label={`${m} arrows from one point`}>
          {fan.map((p, k) => (
            <path key={k} d={`M150 150L${put(p)}`} />
          ))}
          {s && <path className="aid" d={s.how === "sum" ? `M${put(u)}L${put(made)}L${put(w)}` : `M${put(u)}L${put(w)}`} />}
          <path className="short" d={`M150 150L${put(made)}`} />
          <circle cx={150} cy={150} r={5} />
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
            <p>The arrows have the length {now === 1 ? "1" : `about ${now.toFixed(3)}`}.</p>
            {s ? (
              <p>
                The thick arrow is the {s.how} of two of them. Its length is about {(now * s.length).toFixed(3)}. {deep === 0 ? "So the arrow at the beginning was not a shortest one." : "It becomes shorter and shorter, and no arrow is the shortest."}
              </p>
            ) : (
              <p>The thick arrow is the difference of two neighbours. It is {m === 6 ? "exactly as long as they are" : "longer than they are"}. Nothing speaks against this order.</p>
            )}
            <p>The drawing is enlarged or reduced where this is needed. The lengths are in units of the first arrow.</p>
          </div>
          <div className="choose">
            <button type="button" disabled={!s || deep > 4} onClick={() => dive(deep + 1)}>
              Turn the thick arrow
            </button>
            <button type="button" disabled={!deep} onClick={() => dive(0)}>
              Back to the beginning
            </button>
          </div>
        </div>
      </div>
    </>
  );
}
