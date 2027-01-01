"use client";

import type { CSSProperties, ReactNode } from "react";

/** A small table: the names of its columns and rows, and what stands in each place. */
export function Grid({ cols, rows, corner, label, cell }: { cols: ReactNode[]; rows: ReactNode[]; corner?: ReactNode; label: string; cell: (row: number, col: number) => ReactNode }) {
  return (
    <div className="ctable ctable--few" role="group" aria-label={label} style={{ "--n": cols.length } as CSSProperties}>
      <i>{corner}</i>
      {cols.map((c, j) => (
        <i key={`c${j}`}>{c}</i>
      ))}
      {rows.map((r, i) => [<i key={`r${i}`}>{r}</i>, ...cols.map((_, j) => cell(i, j))])}
    </div>
  );
}
