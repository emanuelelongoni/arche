"use client";

import { useMemo, useState } from "react";

export interface TranslatesState {
  n: number;
  set: number[];
}
export const TRANSLATES: TranslatesState = { n: 12, set: [0, 4, 8] };

/** A subset of ℤ/n, chosen by hand, and every set one gets by sliding it. */
export function Translates({ state, onChange }: { state?: Partial<TranslatesState>; onChange?: (s: TranslatesState) => void }) {
  const [own, setOwn] = useState<TranslatesState>({ ...TRANSLATES, ...state });
  const set = (s: TranslatesState) => (setOwn(s), onChange?.(s));
  const { n } = own;
  const rows = useMemo(() => {
    const by = new Map<string, { set: Set<number>; names: number[] }>();
    for (let a = 0; a < n; a++) {
      const moved = own.set.map((s) => (s + a) % n).sort((p, q) => p - q);
      const key = moved.join();
      const row = by.get(key) ?? { set: new Set(moved), names: [] };
      row.names.push(a);
      by.set(key, row);
    }
    return [...by.values()];
  }, [n, own.set]);
  const total = rows.reduce((s, r) => s + r.set.size, 0);
  const cut = total === n;
  const toggle = (x: number) => {
    const next = own.set.includes(x) ? own.set.filter((y) => y !== x) : [...own.set, x].sort((a, b) => a - b);
    if (next.length) set({ n, set: next });
  };
  const count = (x: number) => rows.filter((r) => r.set.has(x)).length;
  return (
    <div className="slides" data-study="">
      <div className="pairs__set">
        <label>
          in
          <select value={n} onChange={(e) => set({ n: Number(e.target.value), set: own.set.filter((x) => x < Number(e.target.value)) })}>
            {[4, 6, 8, 9, 10, 12].map((m) => (
              <option key={m} value={m}>
                ℤ/{m}
              </option>
            ))}
          </select>
        </label>
      </div>
      <div className="slides__grid" style={{ gridTemplateColumns: `minmax(64px, auto) repeat(${n}, minmax(0, 1fr))` }}>
        <span className="slides__name">
          <i>S</i>
        </span>
        {Array.from({ length: n }, (_, x) => (
          <button key={x} type="button" aria-pressed={own.set.includes(x)} aria-label={`${x} in S`} onClick={() => toggle(x)}>
            {x}
          </button>
        ))}
        {rows.map((r) => [
          <span key={`n${r.names[0]}`} className="slides__name" title={`Moved by ${r.names.join(", ")}`}>
            {r.names.length > 4 ? `${r.names.slice(0, 3).join(", ")} …` : r.names.join(", ")}
          </span>,
          ...Array.from({ length: n }, (_, x) => <i key={`${r.names[0]} ${x}`} data-on={r.set.has(x) || undefined} data-met={(r.set.has(x) && count(x) > 1) || undefined} />),
        ])}
      </div>
      <p className="pairs__say" aria-live="polite">
        {rows.length === 1 ? "Every move gives the same set" : `The moves give ${rows.length} different sets`}
        {rows.length === 1 ? "." : cut ? ", and no two of them overlap." : ", and some of them overlap."}
      </p>
    </div>
  );
}
