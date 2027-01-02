"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { about, dec } from "../numbers";
import { faded, plain } from "./border";
import "./series.css";

const [L, B, W, N] = [30, 260, 15, 60];

/** The reader's own rhythm for the lamp, averaged with equal weights and with those of the power series. */
export default function Rhythm() {
  const [on, set] = useState([true, false, false, true, false]);
  const [h, setH] = useState(90);
  const x = h / 100;
  const n = Math.round(1 / (1 - x));
  const [f, g] = [faded(on, x), plain(on, n)];
  const top = 200 / (1 - x);
  const count = on.filter(Boolean).length;
  return (
    <>
      <p>Press the lamps, and make a rhythm of your own. It is repeated for ever. On is 1 and off is 0, and these are the partial sums of a sum with the terms 1, −1 and 0.</p>
      <p className="lamps">
        {on.map((v, i) => (
          <button key={i} type="button" className="lamp" aria-pressed={v} aria-label={`Step ${i + 1} of the rhythm`} onClick={() => set(on.map((o, j) => (j === i ? !o : o)))} />
        ))}
        <button type="button" className="drill__link" disabled={on.length === 8} onClick={() => set([...on, false])}>longer</button>
        <button type="button" className="drill__link" disabled={on.length === 2} onClick={() => set(on.slice(0, -1))}>shorter</button>
      </p>
      <p>
        The power series looks at it with the weights (1 − <i>x</i>)<i>x</i><sup><i>k</i></sup>, for <i>x</i> = <Scrub value={h} min={50} max={99} px={10} label="The number x, in hundredths" show={(v) => dec(v / 100, 2)} on={setH} />
      </p>
      <svg viewBox="0 0 960 290" className="art" role="img" aria-label="The first sixty steps with their weights">
        <path className="axis" d={`M${L} ${B}H${L + N * W}`} />
        {Array.from({ length: N }, (_, k) => {
          const v = Math.round((1 - x) * x ** k * Math.min(top, 1500) * 10) / 10;
          return <rect key={k} className={on[k % on.length] ? "weight-on" : "weight-off"} x={L + k * W + 1} width={W - 2} y={B - v} height={v} />;
        })}
      </svg>
      <p className="cap">The first {N} steps. The heights are in proportion to the weights, in a scale that changes with <i>x</i>. Very small weights cannot be seen. Dark if the lamp is on.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.5em" } as React.CSSProperties}>
        <p className="big">Of all the weight, {about(f, 3)} is dark.</p>
        <p>This counts the steps after the first {N} too. With equal weights for the first {n} steps ({Number.isInteger(100 / (100 - h)) ? "" : "about "}1/(1 − <i>x</i>)) it is {about(g, 3)}.</p>
        <p>{count === 0 || count === on.length ? "This lamp never changes. All its partial sums are the same number, and every average is this number." : <>Say in advance where the two numbers go if <i>x</i> goes to 1. Then bring <i>x</i> closer to 1.</>}</p>
      </div>
    </>
  );
}
