"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { add, bits } from "./columns";
import "../alg-shared/small.css";

const Sum = ({ a, b }: { a: string; b: string }) => {
  const s = add(a, b);
  const w = Math.max(a.length, b.length, s.sum.length);
  const row = (t: string, style?: React.CSSProperties) => <span style={{ display: "block", ...style }}>{t.padStart(w, "\u2007")}</span>;
  return (
    <span className="column" role="img" aria-label={`${a} and ${b} give ${s.sum}`}>
      {row(s.up.slice(-w).replaceAll(" ", "\u2007"), { color: "var(--other)" })}
      {row(a)}
      {row(b)}
      {row(s.sum, { borderTop: "1px solid var(--moss)", fontWeight: 600 })}
    </span>
  );
};

/** Three numbers in strokes and in noughts and ones, with the brackets in both places. */
export default function Strokes() {
  const [t, set] = useState([5, 3, 6]);
  const n = (i: number, name: string) => <Scrub value={t[i]} min={0} max={12} label={name} on={(v) => set(t.map((o, j) => (i === j ? v : o)))} />;
  const [a, b, c] = t.map(bits);
  const [ab, bc] = [add(a, b), add(b, c)];
  const [l, r] = [add(ab.sum, c), add(a, bc.sum)];
  const kinds = ["var(--canopy)", "var(--other)", "var(--ink-3)"];
  return (
    <>
      <p>
        Take three numbers of your own: {n(0, "The first number")}, {n(1, "The second number")} and {n(2, "The third number")}.
      </p>
      <p className="strokes" aria-label={`${t[0] + t[1] + t[2]} strokes`} role="img">
        {t.map((k, i) => (
          <span key={i} style={{ color: kinds[i] }}>
            {"|".repeat(k)}
          </span>
        ))}
      </p>
      <div className="duo duo--even">
        {[
          { first: [a, b], then: [ab.sum, c], s: [ab, l], say: "first the two on the left" },
          { first: [b, c], then: [a, bc.sum], s: [bc, r], say: "first the two on the right" },
        ].map((w) => (
          <div key={w.say}>
            <span className="lab">{w.say}</span>
            <div className="columns">
              <Sum a={w.first[0]} b={w.first[1]} />
              <Sum a={w.then[0]} b={w.then[1]} />
            </div>
          </div>
        ))}
      </div>
      <div aria-live="polite" style={{ minHeight: "6em" }}>
        <p className="big">Both ways end in {l.sum}.</p>
        <p>
          {ab.sum === bc.sum && a === c ? "The two ways are nearly the same here." : `On the way there stood ${ab.sum} on the left and ${bc.sum} on the right.`} Carried: {ab.carries + l.carries} times on the left, {bc.carries + r.carries} times on the right. In the row of strokes there is nothing to compare.
        </p>
      </div>
    </>
  );
}
