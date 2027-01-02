"use client";

import { useState } from "react";
import { isPlane, NAMES, plane } from "./wedge";
import "./wedge.css";

const bits = (n: number) => [4, 2, 1].map((b) => (n & b ? 1 : 0));

/** All 64 elements over the field with two elements. The reader chooses one and sees whether it is a plane. */
export default function ThirtyFive() {
  const [p, put] = useState([1, 0, 0, 1, 0, 0]);
  const [show, setShow] = useState(false);
  const row = p[0] * 4 + p[1] * 2 + p[2];
  const col = p[3] * 4 + p[4] * 2 + p[5];
  const three = plane(p);
  const terms = NAMES.filter((_, i) => p[i]);
  return (
    <>
      <div className="choose" role="group" aria-label="The products that are added">
        {NAMES.map((n, i) => <button key={n} type="button" aria-pressed={p[i] === 1} onClick={() => put(p.map((x, j) => (j === i ? 1 - x : x)))}><i>e</i><sub>{n[0]}</sub> ∧ <i>e</i><sub>{n[1]}</sub></button>)}
      </div>
      <div className="duo">
        <svg viewBox="0 0 208 208" className="lw lw-cells" style={{ maxWidth: 300 }} role="img" aria-label={show ? "The 64 elements, with the 35 planes filled" : "The 64 elements"}>
          {Array.from({ length: 64 }, (_, k) => {
            const [i, j] = [k >> 3, k & 7];
            const q = [...bits(i), ...bits(j)];
            const now = i === row && j === col;
            return <rect key={k} x={4 + 25 * j} y={4 + 25 * i} width={21} height={21} rx={4} className={now ? "at" : undefined} data-p={((show || now) && k > 0 && isPlane(q)) || undefined} />;
          })}
        </svg>
        <div className="duo__say" aria-live="polite">
          <p>{terms.length ? terms.map((n, i) => <span key={n}>{i > 0 && " + "}<i>e</i><sub>{n[0]}</sub> ∧ <i>e</i><sub>{n[1]}</sub></span>) : "0"}</p>
          <p className="big">{!terms.length ? "Zero" : three ? "A plane" : "No plane"}</p>
          <p>{!terms.length ? "Choose some of the six products." : three ? `Its three vectors other than 0 are ${three.join(", ")}, each written with its four coordinates.` : "No two vectors have this product."}</p>
          <p><button type="button" className="btn" aria-pressed={show} onClick={() => setShow(!show)}>Show all planes</button></p>
        </div>
      </div>
    </>
  );
}
