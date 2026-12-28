"use client";

import { useState } from "react";
import { towards } from "../../lib/days/target";

const AFTER = [10, 100, 1000, 10000];
/** The way there as a picture: the purse after each of the first payments. */
function Way({ target }: { target: number }) {
  const { payments } = towards(target, 60);
  let total = 0;
  const purse = [0, ...payments.map((p) => (total += 1 / p))];
  const [x, y] = [(n: number) => (n * 440) / 60 + 20, (v: number) => 170 - 34 * v];
  return (
    <svg className="target__way" viewBox="0 0 480 250" aria-hidden="true">
      <path d={`M20 ${y(0)}H460`} />
      <path className="target__aim" d={`M20 ${y(target)}H460`} />
      <path className="target__purse" d={`M${purse.map((v, n) => `${x(n).toFixed(1)} ${y(v).toFixed(1)}`).join("L")}`} />
    </svg>
  );
}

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
      <Way target={target} />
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
      <figcaption>The rule: as long as you have too little, or just enough, take the next payment. As soon as you have too much, give the next one back. The line shows your purse over the first sixty payments.</figcaption>
    </figure>
  );
}
