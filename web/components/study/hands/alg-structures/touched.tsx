"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { HOURS, gcd, rowsOf } from "./heaps";
import "../alg-shared/small.css";

const BY = [1, 2, 3, 4, 6, 12];

/** A part of the clock and heaps by a remainder: which heaps the part touches, and what is left of them inside it. */
export default function Touched() {
  const [i, setI] = useState(3);
  const [j, setJ] = useState(4);
  const [m, d] = [BY[i], BY[j]];
  const rows = [...Array(m).keys()].map((r) => HOURS.filter((h) => h % m === r));
  const hit = rows.filter((r) => r.some((h) => h % d === 0));
  const t = hit.length;
  const inside = 12 / d / t;
  return (
    <>
      <p>
        Two hours are in one heap if they agree modulo <Scrub value={i} min={0} max={5} px={24} label="Heaps by the remainder modulo" show={(v) => BY[v]} on={setI} />. The part B consists of the multiples of <Scrub value={j} min={0} max={5} px={24} label="B consists of the multiples of" show={(v) => BY[v]} on={setJ} />.
      </p>
      <div className="duo duo--even">
        <div className="heaprow" style={{ minHeight: 190 }}>
          {rows.map((r, k) => (
            <div key={k} style={{ opacity: hit.includes(r) ? 1 : 0.4 }}>
              <div className="of" style={rowsOf(r.length)}>
              {r.map((h) => (
                <span key={h} style={h % d === 0 ? { fontWeight: 600, color: "var(--air)", background: "var(--canopy)", borderRadius: 5 } : undefined}>
                  {h}
                </span>
              ))}
              </div>
            </div>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">
            {t === m ? (m === 1 ? "B touches the only heap." : `B touches all ${m} heaps.`) : `B touches ${t} of ${m} heaps.`}
          </p>
          <p>
            Inside B {t === 1 ? "it has" : "each of them has"} {inside} of its {12 / m} {12 / m === 1 ? "hour" : "hours"}. The touched {t === 1 ? "heap has" : "heaps together have"} {(t * 12) / m} {t === 1 && m === 12 ? "hour" : "hours"}: the multiples of {gcd(m, d) === 12 ? "12, only 0" : gcd(m, d)}.
          </p>
          <p>Whether you divide B or this larger part, you get {t === 1 ? "one class" : `${t} classes, and they are added in the same way`}.</p>
        </div>
      </div>
    </>
  );
}
