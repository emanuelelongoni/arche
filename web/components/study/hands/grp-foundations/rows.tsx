"use client";

import type { ReactNode } from "react";
import { upTo } from "./groups";
import { raised, type Look } from "./parts";
import "./rows.css";

const STEP = 22;
/** The numbers 0, …, last in a row, some of them marked. The first of several rows may carry the numbers. */
export function Strip({ name, last, look, numbers, label }: { name: ReactNode; last: number; look: (k: number) => Look; numbers?: boolean; label: string }) {
  return (
    <>
      <p className="strip__n">{name}</p>
      <svg viewBox={`0 ${numbers ? -26 : 0} ${(last + 1) * STEP} ${numbers ? 46 : 20}`} className="art strip__s" role="img" aria-label={label}>
        {upTo(last + 1).map((k) => (
          <circle key={k} cx={(k + 0.5) * STEP} cy={10} r={7} data-look={look(k)} />
        ))}
        {numbers &&
          upTo(last + 1)
            .filter((k) => k % 5 === 0)
            .map((k) => (
              <text key={k} x={(k + 0.5) * STEP} y={-5}>
                {k}
              </text>
            ))}
      </svg>
    </>
  );
}

/** A table with a place for each pair of a column and a row. */
export function Places({ cols, rows, corner, children, look, now, pick, label }: { cols: string[]; rows: string[]; corner: string; children: (row: number, col: number) => string; look: (row: number, col: number) => Look; now?: [number, number]; pick?: (row: number, col: number) => void; label: string }) {
  return (
    <div className="places" role="group" aria-label={label} style={{ "--n": cols.length } as React.CSSProperties}>
      <span>{corner}</span>
      {cols.map((c, j) => (
        <span key={j}>{raised(c)}</span>
      ))}
      {rows.map((r, i) => [
        <span key={`row ${r}`}>{raised(r)}</span>,
        ...cols.map((c, j) => (
          <button key={j} type="button" aria-label={`Row ${r}, column ${c}: ${children(i, j) || "empty"}`} aria-pressed={now?.[0] === i && now[1] === j} data-look={look(i, j)} onClick={() => pick?.(i, j)}>
            {children(i, j)}
          </button>
        )),
      ])}
    </div>
  );
}
