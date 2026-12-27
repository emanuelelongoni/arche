"use client";

import type { CSSProperties, ReactNode } from "react";
import "./parts.css";

export type Shade = "yes" | "warm" | "off" | undefined;

/** A row of numbers. With `on` each can be touched. `shade` says how one is marked, `at` which one is chosen. */
export function Chips<T>({ of, label, shade, at, on, say, before }: { of: T[]; label: string; shade?: (x: T, i: number) => Shade; at?: number; on?: (x: T, i: number) => void; say?: (x: T) => ReactNode; before?: ReactNode }) {
  return (
    <div className={before === undefined ? "chips" : "chips chips--row"} role="group" aria-label={label}>
      {before !== undefined && <small>{before}</small>}
      {of.map((x, i) => {
        const said = say ? say(x) : String(x);
        return on ? (
          <button key={i} type="button" data-on={shade?.(x, i)} aria-pressed={i === at} onClick={() => on(x, i)}>
            {said}
          </button>
        ) : (
          <span key={i} data-on={shade?.(x, i)}>
            {said}
          </span>
        );
      })}
    </div>
  );
}

/** A matrix, by its rows. */
export const Mat = ({ rows, label }: { rows: ReactNode[][]; label?: string }) => (
  <span className="ringmat" role={label && "img"} aria-label={label} style={{ "--n": rows[0].length } as CSSProperties}>
    {rows.flat().map((x, i) => (
      <span key={i}>{x}</span>
    ))}
  </span>
);

/** The words beside a tool. They keep their height while they change. */
export const Say = ({ high, children }: { high: string; children: ReactNode }) => (
  <div className="duo__say" aria-live="polite" style={{ "--say": high } as CSSProperties}>
    {children}
  </div>
);

/** x, y and z */
export const and = (all: (string | number)[]) => (all.length < 2 ? String(all[0] ?? "") : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);
export const count = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
/** Exponents, as small raised numbers in plain text. */
export const raised = (n: number) => [...String(n)].map((c) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[Number(c)] ?? "⁻").join("");
