"use client";

import { useState } from "react";
import { say, useClock } from "./clock";

export interface CasesState {
  law: "square" | "speed" | "none";
  /** How many cases are put into one another on the left. */
  n: number;
  high: number;
  low: number;
}
export const CASES: CasesState = { law: "square", n: 4, high: 2, low: 1 };

const G = 9.8;
/** The way after which a single case notices the air, in metres. It is an estimate. */
const LENGTH = 0.2;

/** The way that n nested cases have fallen after the time t. */
export function fallen(law: CasesState["law"], n: number, t: number) {
  if (law === "none") return (G / 2) * t * t;
  if (law === "square") {
    const l = n * LENGTH;
    return l * Math.log(Math.cosh(t * Math.sqrt(G / l)));
  }
  const w = n * Math.sqrt(G * LENGTH);
  const tau = w / G;
  return w * (t - tau * (1 - Math.exp(-t / tau)));
}

/** The time of arrival from the height h. */
export function arrives(law: CasesState["law"], n: number, h: number) {
  let a = 0;
  let b = 10;
  for (let i = 0; i < 50; i++) {
    const c = (a + b) / 2;
    if (fallen(law, n, c) < h) a = c;
    else b = c;
  }
  return b;
}

/** A race of paper cases from two heights. */
export function Cases({ state, onChange }: { state?: Partial<CasesState>; onChange?: (s: CasesState) => void }) {
  const [own, setOwn] = useState<CasesState>({ ...CASES, ...state });
  const { law, n, high, low } = own;
  const times = [arrives(law, n, high), arrives(law, 1, low)];
  const clock = useClock(Math.max(...times) + 0.1);
  const set = (s: Partial<CasesState>) => {
    clock.stop();
    const next = { ...own, ...s };
    setOwn(next);
    onChange?.(next);
  };
  const t = clock.t ?? 0;
  const over = clock.t !== null && !clock.running;
  const top = Math.max(high, low);
  const scale = 170 / top;
  const Y = (h: number) => 196 - h * scale;
  const body = (x: number, count: number, h: number, at: number) => {
    const y = Y(Math.max(0, h - fallen(law, count, Math.min(t, at))));
    return Array.from({ length: count }, (_, i) => (
      <path key={i} className="l" d={`M${x - 17} ${y - 10 - i * 2}L${x - 11} ${y - i * 2}H${x + 11}L${x + 17} ${y - 10 - i * 2}`} />
    ));
  };
  const gap = times[0] - times[1];
  const words = gap === 0 ? "Both arrive together." : Math.abs(gap) < 0.005 ? "Less than 0.005 seconds lie between them." : `${gap > 0 ? (n === 1 ? "The right one" : "The single one") : n === 1 ? "The left one" : `The ${n}`} arrives first, by ${say(Math.abs(gap), 2)} seconds.`.replace(/^The (\d) arrives/, "The $1 arrive");
  const height = (k: "high" | "low", name: string) => (
    <label>
      {name}
      <select value={own[k]} onChange={(e) => set({ [k]: Number(e.target.value) })}>
        {[0.5, 1, 1.5, 2, 3, 4, 6].map((h) => (
          <option key={h} value={h}>
            {h} m
          </option>
        ))}
      </select>
    </label>
  );
  return (
    <div className="motion" data-study="">
      <div className="motion__set">
        <label>
          the push of the air
          <select value={law} onChange={(e) => set({ law: e.target.value as CasesState["law"] })}>
            <option value="square">goes with v²</option>
            <option value="speed">goes with v</option>
            <option value="none">is 0</option>
          </select>
        </label>
        <label>
          on the left
          <select value={n} onChange={(e) => set({ n: Number(e.target.value) })}>
            {[1, 4, 9].map((c) => (
              <option key={c} value={c}>
                {c === 1 ? "1 case" : `${c} cases`}
              </option>
            ))}
          </select>
        </label>
        {height("high", "from")}
        {height("low", n === 1 ? "the right one from" : "the single one from")}
      </div>
      <svg viewBox="0 0 300 214" className="fig" role="img" aria-label="Paper cases that fall from two heights">
        <path className="l" d="M50 197H250" />
        <path className="h" strokeDasharray="3 4" d={`M70 ${Y(high)}H130M170 ${Y(low)}H230`} />
        {body(100, n, high, times[0])}
        {body(200, 1, low, times[1])}
        <text x={62} y={Y(high) + 5} textAnchor="end">
          {high} m
        </text>
        <text x={238} y={Y(low) + 5}>
          {low} m
        </text>
      </svg>
      <p className="motion__do">
        <button type="button" onClick={clock.start} disabled={clock.running}>
          Let go
        </button>
        <span aria-live="polite">{over ? words : `The race runs as fast as the real one. ${law === "none" ? "Without air the speed of every case grows by 9.8 metres per second in each second." : "The final speed of a single case is taken as 1.4 metres per second, which is an estimate."}`}</span>
      </p>
    </div>
  );
}
