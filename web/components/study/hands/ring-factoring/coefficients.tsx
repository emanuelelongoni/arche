"use client";

import { Fragment } from "react";
import { Scrub } from "../kit";
import { raised } from "../ring-shared/parts";

/** A polynomial whose coefficients can be pulled, the highest power first. The leading one stays, unless `lead` is given. */
export function Coefficients({ f, min, max, on, px = 12, lead = false }: { f: number[]; min: number; max: number; on: (f: number[]) => void; px?: number; lead?: boolean }) {
  const n = f.length - 1;
  return (
    <span className="ownpoly">
      {f
        .map((c, i) => ({ c, i }))
        .reverse()
        .map(({ c, i }) => (
          <Fragment key={i}>
            <span>
              {i < n && " + "}
              {i === n && !lead ? null : <Scrub value={c} min={i === n ? 1 : min} max={max} px={px} label={i ? `Coefficient of X to the power ${i}` : "Constant term"} on={(v) => on(f.map((x, k) => (k === i ? v : x)))} />}
              {i > 0 && (
                <i>
                  {" "}
                  X{i > 1 && raised(i)}
                </i>
              )}
            </span>
          </Fragment>
        ))}
    </span>
  );
}
