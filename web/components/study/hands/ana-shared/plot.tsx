"use client";

import type { CSSProperties, ReactNode } from "react";
import "./shared.css";

export const round = (v: number) => Number(v.toFixed(1));

/** A path through values of a function between a and b. Values far outside are cut, so that the path stays short. */
export const graph = (f: (x: number) => number, X: (x: number) => number, Y: (y: number) => number, a: number, b: number, n = 240) =>
  "M" +
  Array.from({ length: n + 1 }, (_, i) => a + ((b - a) * i) / n)
    .map((x) => `${round(X(x))} ${round(Math.min(3000, Math.max(-3000, Y(f(x)))))}`)
    .join("L");

/** The words beside a picture. `tall` is how much room they may come to need. */
export const Said = ({ tall, children }: { tall: string; children: ReactNode }) => (
  <div className="duo__say" aria-live="polite" style={{ "--say": tall } as CSSProperties}>
    {children}
  </div>
);
export const Act = ({ on, off, children }: { on: () => void; off?: boolean; children: ReactNode }) => (
  <button type="button" className="drill__link" onClick={on} disabled={off}>
    {children}
  </button>
);
