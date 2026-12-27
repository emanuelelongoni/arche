"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { STEPS, correct, show, step, type Line } from "./lines";
import "../alg-shared/small.css";

const run = (steps: number[], strict: boolean) => steps.reduce<Line[]>((ls, k) => [...ls, step(ls.at(-1), k, strict) as Line], []);
const MOST = 9;

/** The reader writes a proof line by line. The book refuses what the rules forbid, and beside each line stands whether it is correct in the integers. */
export default function Bookkeeping() {
  const [loose, setLoose] = useState(0);
  const [steps, set] = useState<number[]>([0]);
  const [no, refuse] = useState("");
  const strict = !loose;
  const lines = run(steps, strict);
  const bad = lines.findIndex((l) => !correct(l));
  const last = lines.at(-1);
  const zeroAll = last && !last.under && show(last.f) === "∀x x = 0";
  const press = (k: number) => {
    const r = step(last, k, strict);
    if (typeof r === "string") return refuse(r);
    refuse("");
    set([...steps, k]);
  };
  return (
    <>
      <p>Write a proof yourself. Each key makes the next line out of the last one. Can you get “every number is zero”?</p>
      <Choose names={["with the condition on x", "without it"]} at={loose} on={(i) => (setLoose(i), set([0]), refuse(""))} label="The rule for “every”" />
      <div className="keyrow" role="group" aria-label="Steps">
        {STEPS.map((s, k) => (
          <button key={s} type="button" disabled={lines.length >= MOST || (k === 0) !== !lines.length} onClick={() => press(k)}>
            {s}
          </button>
        ))}
        <button type="button" disabled={!steps.length} onClick={() => (set(steps.slice(0, -1)), refuse(""))}>
          take back
        </button>
      </div>
      <div className="duo duo--even">
        <div style={{ overflowX: "auto", minHeight: 250 }}>
          <table className="cellgrid" style={{ margin: 0 }}>
            <thead>
              <tr>
                <th />
                <th style={{ padding: "0 8px" }}>assumed</th>
                <th style={{ padding: "0 8px" }}>claimed</th>
                <th style={{ padding: "0 8px" }}>in the integers</th>
              </tr>
            </thead>
            <tbody>
              {lines.map((l, i) => (
                <tr key={i}>
                  <th scope="row">{i + 1}</th>
                  <td style={{ whiteSpace: "nowrap", color: "var(--ink)", padding: "3px 8px" }}>{l.under ? "x = 0" : "–"}</td>
                  <td style={{ whiteSpace: "nowrap", color: "var(--ink)", padding: "3px 8px" }}>{show(l.f)}</td>
                  <td style={correct(l) ? undefined : { color: "var(--miss)" }}>{correct(l) ? "correct" : "not correct"}</td>
                </tr>
              ))}
            </tbody>
          </table>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          {no ? (
            <p className="big">{no}</p>
          ) : zeroAll ? (
            <>
              <p className="big">Every number is zero.</p>
              <p>Nothing is assumed any more. The first line that is not correct is line {bad + 1}, and it was made by the step without the condition.</p>
            </>
          ) : last ? (
            <>
              <p className="big">{bad < 0 ? "All lines are correct." : `Line ${bad + 1} is not correct.`}</p>
              <p>
                Line {lines.length}: {last.why}.
              </p>
              <p>{bad < 0 ? (strict ? "Whatever you press, this will stay so." : "") : "All the others were made by allowed steps. But they stand on this one."}</p>
            </>
          ) : (
            <p className="big">Begin with an assumption.</p>
          )}
        </div>
      </div>
    </>
  );
}
