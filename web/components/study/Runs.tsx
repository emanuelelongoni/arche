"use client";

import { useState } from "react";

export interface RunsState {
  /** By how much each number of a run is larger than the one before. */
  step: number;
  /** The last number in the table. */
  upto: number;
  n: number;
  /** 1 where the text speaks of this step only, and nothing should lead away from it. */
  fixed?: number;
}
export const RUNS: RunsState = { step: 1, upto: 20, n: 9 };

/** The runs of two or more positive numbers, each larger than the last by `step`, with the sum n: their first numbers and lengths. */
export function runsOf(n: number, step: number): { first: number; terms: number }[] {
  const out = [];
  for (let k = 2; ; k++) {
    const rest = n - (step * k * (k - 1)) / 2;
    if (rest < k) return out;
    if (rest % k === 0) out.push({ first: rest / k, terms: k });
  }
}
/** Said in full if it is short. */
const said = (first: number, terms: number, step: number) => {
  const all = Array.from({ length: terms }, (_, i) => first + i * step);
  return (terms > 8 ? [...all.slice(0, 3), "…", all[terms - 1]] : all).join(" + ");
};

/** A table of numbers. Pressing one shows the runs that add up to it. */
export function Runs({ state, onChange }: { state?: Partial<RunsState>; onChange?: (s: RunsState) => void }) {
  const [own, setOwn] = useState<RunsState>({ ...RUNS, ...state });
  const set = (s: Partial<RunsState>) => {
    const next = { ...own, ...s };
    setOwn(next);
    onChange?.(next);
  };
  const { step, upto, n } = own;
  // In a short table one finds out by trying, and only what was tried is marked.
  const [tried, setTried] = useState<number[]>([n]);
  const short = upto <= 20;
  const runs = runsOf(n, step);
  return (
    <div className="runs" data-study="">
      {!own.fixed && (
        <p className="runs__step" role="group" aria-label="Each number larger by">
          Each number larger by{" "}
          {[1, 2, 3, 4].map((d) => (
            <button key={d} type="button" className="btn" aria-pressed={d === step} onClick={() => (setTried([n]), set({ step: d }))}>
              {d}
            </button>
          ))}
        </p>
      )}
      <div className="runs__table" role="group" aria-label={`The numbers from 1 to ${upto}`}>
        {Array.from({ length: upto }, (_, i) => i + 1).map((x) => {
          const none = (!short || tried.includes(x)) && !runsOf(x, step).length;
          return (
            <button key={x} type="button" aria-pressed={x === n} data-none={none || undefined} aria-label={none ? `${x}, no run` : String(x)} onClick={() => (setTried((t) => [...t, x]), set({ n: x }))}>
              {x}
            </button>
          );
        })}
      </div>
      <p className="runs__say" aria-live="polite">
        {runs.length ? runs.map((r) => <span key={r.terms}>{`${n} = ${said(r.first, r.terms, step)}`}</span>) : <span>{n} is not the sum of a run of two or more.</span>}
      </p>
      <p className="quiet runs__key">A dashed ring: {short && "tried, and "}there is no run.</p>
    </div>
  );
}
