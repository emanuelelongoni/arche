"use client";

import { useState } from "react";

/** How many things lie in A alone, in both, in B alone and in neither, for A the fish and B the swimmers. */
export interface RegionsState {
  a: number;
  ab: number;
  b: number;
  rest: number;
}
export const REGIONS: RegionsState = { a: 1, ab: 2, b: 0, rest: 2 };
const MOST = 6;

type Region = keyof RegionsState;
const NAMES: Record<Region, string> = { a: "fish that do not swim", ab: "fish that swim", b: "swimmers that are not fish", rest: "neither" };

export const SENTENCES: { words: string; holds: (s: RegionsState) => boolean }[] = [
  { words: "Every fish is swimming.", holds: (s) => s.a === 0 },
  { words: "Some fish is swimming.", holds: (s) => s.ab > 0 },
  { words: "No fish is swimming.", holds: (s) => s.ab === 0 },
  { words: "Most fish are swimming.", holds: (s) => s.ab > s.a },
  { words: "Only fish are swimming.", holds: (s) => s.b === 0 },
];

/** Where the dots of a region stand: rows of two around a middle point. */
function places(region: Region, n: number) {
  if (region === "rest") return Array.from({ length: n }, (_, i) => ({ x: 26 + i * 20, y: 184 }));
  const middle = { a: 96, ab: 170, b: 244 }[region];
  const rows = Math.ceil(n / 2);
  return Array.from({ length: n }, (_, i) => ({
    x: middle + (i === n - 1 && n % 2 ? 0 : i % 2 ? 10 : -10),
    y: 92 + (Math.floor(i / 2) - (rows - 1) / 2) * 22,
  }));
}

/** Two sets drawn as circles. Dots are added and taken away, and five sentences say whether they are true. */
export function Regions({ state, onChange }: { state?: Partial<RegionsState>; onChange?: (s: RegionsState) => void }) {
  const [own, setOwn] = useState<RegionsState>({ ...REGIONS, ...state });
  const [changed, setChanged] = useState<string[]>([]);
  const step = (region: Region, by: number) => {
    const next = { ...own, [region]: own[region] + by };
    if (next[region] < 0 || next[region] > MOST) return;
    setChanged(SENTENCES.filter((t) => t.holds(own) !== t.holds(next)).map((t) => t.words));
    setOwn(next);
    onChange?.(next);
  };
  return (
    <div className="regions" data-study="">
      <div className="regions__two">
        <svg className="fig" viewBox="0 0 340 200" role="img" aria-label={(Object.keys(NAMES) as Region[]).map((r) => `${own[r]} ${NAMES[r]}`).join(", ")}>
          <circle className="l" cx="128" cy="92" r="74" />
          <circle className="l" cx="212" cy="92" r="74" />
          <text className="i" x="70" y="22" textAnchor="end">
            fish
          </text>
          <text className="i" x="270" y="22">
            swimming
          </text>
          {(Object.keys(NAMES) as Region[]).flatMap((r) => places(r, own[r]).map((p, i) => <circle key={`${r}${i}`} className={r === "rest" ? "c" : r === "b" ? "b" : "a"} cx={p.x} cy={p.y} r="6.5" />))}
        </svg>
        <ul className="regions__set">
          {(Object.keys(NAMES) as Region[]).map((r) => (
            <li key={r}>
              <button type="button" aria-label={`One less: ${NAMES[r]}`} disabled={own[r] === 0} onClick={() => step(r, -1)}>
                −
              </button>
              <b>{own[r]}</b>
              <button type="button" aria-label={`One more: ${NAMES[r]}`} disabled={own[r] === MOST} onClick={() => step(r, 1)}>
                +
              </button>
              <span>{NAMES[r]}</span>
            </li>
          ))}
        </ul>
      </div>
      <ul className="regions__say">
        {SENTENCES.map((t) => (
          <li key={t.words} data-on={t.holds(own) || undefined} data-changed={changed.includes(t.words) || undefined}>
            <span>{t.words}</span>
            <b>{t.holds(own) ? "true" : "false"}</b>
          </li>
        ))}
      </ul>
      <p className="pairs__say" aria-live="polite">
        {changed.length ? `Changed with this step: ${changed.map((w) => `“${w.slice(0, -1)}”`).join(", ")}.` : "Add or take away a dot. Which sentences change?"}
      </p>
    </div>
  );
}
