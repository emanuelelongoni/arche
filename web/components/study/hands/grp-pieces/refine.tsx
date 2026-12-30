"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { refined } from "./numbers";
import "./pieces.css";

const show = (n: number) => (n === Infinity ? "ℤ" : String(n));

/** Two routes through the whole numbers, each refined by the steps of the other. */
export default function Refine() {
  const [a, setA] = useState(4);
  const [b, setB] = useState(6);
  const { table, first, second } = refined(a, b);
  const list = (steps: number[]) => (
    <>
      {steps.map((m, i) => (i && m === steps[i - 1] ? null : <span key={i}>{m === 1 ? "ℤ" : `${m}ℤ`} &gt; </span>))}0
    </>
  );
  const line = (cells: number[]) => cells.filter((n) => n > 1).map(show).join(", ");
  return (
    <>
      <p>
        First route: ℤ &gt; <Scrub value={a} min={2} max={60} label="First number" on={setA} />ℤ &gt; 0. Second route: ℤ &gt; <Scrub value={b} min={2} max={60} label="Second number" on={setB} />ℤ &gt; 0.
      </p>
      <table className="places places--still">
        <thead>
          <tr>
            <th />
            <th scope="col">to {b}ℤ</th>
            <th scope="col">to 0</th>
          </tr>
        </thead>
        <tbody>
          {table.map((row, i) => (
            <tr key={i}>
              <th scope="row">{i ? "to 0" : `to ${a}ℤ`}</th>
              {row.map((n, j) => (
                <td key={j}>
                  <span data-full={n > 1 || undefined}>{show(n)}</span>
                </td>
              ))}
            </tr>
          ))}
        </tbody>
      </table>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p>
          By rows: {list(first)}, with the pieces {line(table.flat())}.
        </p>
        <p>
          By columns: {list(second)}, with the pieces {line([table[0][0], table[1][0], table[0][1], table[1][1]])}.
        </p>
      </div>
    </>
  );
}
