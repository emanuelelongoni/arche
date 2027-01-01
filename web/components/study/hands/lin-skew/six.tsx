"use client";

import { useState, type CSSProperties } from "react";
import { Scrub, signed } from "../kit";
import { det, skew } from "./skew";
import "../lin-wedge/wedge.css";

/** Six numbers above the diagonal, and the determinant of the alternating matrix. */
export default function Six() {
  const [u, put] = useState([1, 2, 3, 4, 5, 6]);
  const A = skew(u, 4);
  const d = det(A);
  let k = 0;
  return (
    <div className="duo">
      <div className="lw-mat" style={{ "--n": 4, justifySelf: "center", alignSelf: "center" } as CSSProperties}>
        {A.flatMap((r, i) => r.map((v, j) => {
          if (j <= i) return <span key={`${i}${j}`} style={{ color: "var(--ink-4, inherit)" }}>{signed(v || 0)}</span>;
          const n = k++;
          return <span key={`${i}${j}`}><Scrub value={v} min={-9} max={9} label={`Row ${i + 1}, column ${j + 1}`} on={(x) => put(u.map((o, l) => (l === n ? x : o)))} /></span>;
        }))}
      </div>
      <div className="duo__say" aria-live="polite">
        <p>The determinant is</p>
        <p className="big">{d} = {Math.round(Math.sqrt(d))}²</p>
        <p>The root is shown without its sign. Pull the six numbers above the diagonal. Put many of them to 0, and look at one product at a time.</p>
        <p><button type="button" className="btn" onClick={() => put([0, 0, 0, 0, 0, 0])}>All 0</button></p>
      </div>
    </div>
  );
}
