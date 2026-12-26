"use client";

import { useState } from "react";
import { towards } from "../../lib/days/target";

const AFTER = [10, 100, 1000, 10000];
const amount = (x: number) => x.toFixed(4).replace(/^-(?=0\.0000$)/, "").replace("-", "−");

/** Any amount one likes, from the same payments. */
export function Target() {
  const [target, set] = useState(2);
  const first = towards(target, 12).payments;
  return (
    <figure className="tryit target">
      <label>
        I want to end up with <b>{target.toFixed(1).replace("-", "−")}</b>
        <input type="range" min={-2} max={4} step={0.1} value={target} onChange={(e) => set(Number(e.target.value))} />
      </label>
      <p className="target__first">
        {first.map((p) => (
          <span key={p} data-back={p < 0 || undefined}>
            {p > 0 ? "+" : "−"}
            {Math.abs(p) === 1 ? "1" : `1/${Math.abs(p)}`}
          </span>
        ))}
        <span>…</span>
      </p>
      <dl aria-live="polite">
        {AFTER.map((n) => (
          <div key={n}>
            <dt>after {n.toLocaleString("en-GB")}</dt>
            <dd>{amount(towards(target, n).total)}</dd>
          </div>
        ))}
      </dl>
      <figcaption>The rule: as long as you have too little, or just enough, take the next payment. As soon as you have too much, give the next one back.</figcaption>
    </figure>
  );
}
