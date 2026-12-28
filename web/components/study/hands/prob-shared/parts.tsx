"use client";

import type { CSSProperties, ReactNode } from "react";
import { dec } from "../numbers";
import "./prob.css";

/** The words beside a drawing: they keep their height while they change. `narrow` is how tall they may become in the slim column of a tablet. */
export const Say = ({ tall, narrow, children }: { tall: number; narrow: number; children: ReactNode }) => (
  <div className="duo__say pb-say" aria-live="polite" style={{ "--say": `${tall}em`, "--say-narrow": `${narrow}em` } as CSSProperties}>
    {children}
  </div>
);

/** A fraction in lowest terms. */
export function Fr({ n, d }: { n: number; d: number }) {
  return (
    <>
      {n < 0 && "−"}
      {d === 1 ? (
        Math.abs(n)
      ) : (
        <span className="fr">
          <sup>{Math.abs(n)}</sup>⁄<sub>{d}</sub>
        </span>
      )}
    </>
  );
}

export const round = (v: number) => Math.round(v * 10) / 10;

/** The graph of a function as a path. It is broken where it leaves the heights from `low` to `high`. */
export function graph(f: (x: number) => number, from: number, to: number, X: (x: number) => number, Y: (y: number) => number, low = -Infinity, high = Infinity, steps = 120) {
  let out = "";
  let pen = "M";
  for (let i = 0; i <= steps; i++) {
    const x = from + ((to - from) * i) / steps;
    const y = f(x);
    if (!(y >= low && y <= high)) {
      pen = "M";
      continue;
    }
    out += `${pen}${round(X(x))} ${round(Y(y))}`;
    pen = "L";
  }
  return out;
}

/** Sums shown as pieces of a bar. `full` is the length of the whole field, `mark` a place to compare with. */
export function Pieces({ rows, full }: { rows: { name: ReactNode; parts: number[]; says: string; mark?: number }[]; full: number }) {
  return (
    <div className="pb-sum">
      {rows.map((r, i) => [
        <span key={`${i}n`}>{r.name}</span>,
        <span key={`${i}b`} className="pb-sum__bar">
          {r.parts.map((p, j) => (
            <i key={j} style={{ width: `${round((100 * Math.max(0, p)) / full)}%` }} />
          ))}
          {r.mark !== undefined && <u style={{ left: `${round((100 * r.mark) / full)}%` }} />}
        </span>,
        <b key={`${i}v`}>{r.says}</b>,
      ])}
    </div>
  );
}

const exact = (x: number, places: number) => Math.abs(x * 10 ** places - Math.round(x * 10 ** places)) < 1e-6;

/** A number, with "about" where it is rounded. */
export const about = (x: number, places = 2) => `${exact(x, places) ? "" : "about "}${dec(x, places)}`;

/** The same after a sign in a formula: "= 1.2" or "≈ 1.10". */
export const equals = (x: number, places = 2) => `${exact(x, places) ? "=" : "≈"} ${dec(x, places)}`;

/** A number with at most four decimal places, and no more than it needs. */
export const plain = (x: number) => dec(x, [0, 1, 2, 3].find((n) => exact(x, n)) ?? 4);
