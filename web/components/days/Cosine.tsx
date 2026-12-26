"use client";

import { useState } from "react";

const show = (x: number) => x.toFixed(9).replace("-", "−");

/** One key of a calculator, pressed again and again. */
export function Cosine() {
  const [typed, type] = useState("3");
  const [row, set] = useState<number[]>([]);
  const start = Number(typed.replace(",", ".").replace("−", "-"));
  const fine = typed.trim() !== "" && Number.isFinite(start) && Math.abs(start) < 1e9;
  const press = (times: number) => {
    const next = [...row];
    for (let i = 0; i < times; i++) next.push(Math.cos(next.length ? next[next.length - 1] : start));
    set(next);
  };
  return (
    <figure className="cosine">
      <div className="cosine__keys">
        <label>
          A number{" "}
          <input
            inputMode="decimal"
            value={typed}
            size={8}
            onChange={(e) => {
              type(e.target.value);
              set([]);
            }}
          />
        </label>
        <button type="button" disabled={!fine} onClick={() => press(1)}>
          cos
        </button>
        <button type="button" disabled={!fine} onClick={() => press(10)}>
          ten times
        </button>
      </div>
      <ol aria-live="polite">
        {(row.length ? row.slice(-6) : [NaN]).map((x, i) => (
          <li key={Math.max(0, row.length - 6) + i}>
            <small>{Number.isNaN(x) ? "" : Math.max(0, row.length - 6) + i + 1}</small> {Number.isNaN(x) ? "Press the key." : show(x)}
          </li>
        ))}
      </ol>
      <figcaption>The key “cos” of a calculator, with angles in radians. What it means does not matter here. Begin with your year of birth, or with any whole number of at most nine digits, with a minus too if you like.</figcaption>
    </figure>
  );
}
