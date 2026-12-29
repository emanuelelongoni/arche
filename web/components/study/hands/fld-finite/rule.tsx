"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { bits, factorsOf, polynomialOf, run } from "./rules";
import { written } from "./gf";
import "./finite.css";

/** The reader chooses which earlier cards decide the next one, and sees how long the pack becomes. */
export default function Rule() {
  const [n, setN] = useState(4);
  const [near, setNear] = useState<number[]>([1, 2, 3]);
  const back = [...near.filter((b) => b < n), n];
  const u = run(back);
  const f = polynomialOf(back);
  const parts = factorsOf(f);
  const most = 2 ** n - 1;
  const [c, r] = [180, 104];
  const s = Math.min(11, (Math.PI * r) / u.length - 1);
  return (
    <>
      <Choose names={[3, 4, 5, 6].map((k) => `${k} places back`)} at={n - 3} on={(i) => (setN(i + 3), setNear([1]))} label="How far the rule looks back" />
      <p>A card is red if an odd number of these earlier cards is red. The one {n} places before always counts.</p>
      <div className="choose" role="group" aria-label="The cards that count">
        {Array.from({ length: n - 1 }, (_, i) => i + 1).map((b) => (
          <button key={b} type="button" aria-pressed={near.includes(b)} onClick={() => setNear(near.includes(b) ? near.filter((x) => x !== b) : [...near, b])}>
            {b} before
          </button>
        ))}
      </div>
      <div className="duo">
        <svg viewBox="0 0 360 240" className="art" role="img" aria-label={`A ring of ${u.length} cards: ${u.join("")}`}>
          {u.map((v, k) => {
            const t = (2 * Math.PI * k) / u.length;
            return <circle key={k} cx={(c + r * Math.sin(t)).toFixed(1)} cy={(120 - r * Math.cos(t)).toFixed(1)} r={Math.max(3, s)} className={v ? "fin__card fin__card--red" : "fin__card"} />;
          })}
          <text x={c} y={128} className="fin__count">
            {u.length}
          </text>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{u.length === most ? `${most} cards, the longest possible.` : `It repeats after only ${u.length} cards. The longest possible would be ${most}.`}</p>
          <p>
            The polynomial is {written(bits(f), "X")}.{" "}
            {parts.length === 1 ? "It is irreducible." : `It is the product of ${parts.map((p) => `(${written(bits(p), "X")})`).join("")}.`}
          </p>
          <p>{u.length === most ? `Every window of ${n} cards occurs once, except the one with ${n} black cards.` : parts.length === 1 ? "So it is not enough that the polynomial is irreducible." : ""}</p>
        </div>
      </div>
    </>
  );
}
