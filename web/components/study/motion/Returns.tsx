"use client";

import { useMemo, useState } from "react";
import { useClock } from "./clock";

export interface ReturnsState {
  land: keyof typeof LANDS;
  narrow: number;
}
export const RETURNS: ReturnsState = { land: "spring", narrow: 0.4 };

/** Landscapes on [-2, 2], with the push at each place. Where the floor has a corner, the motion is a jump from the floor. */
const LANDS = {
  spring: { name: "a parabola, x²", v: (x: number) => x * x, push: (x: number) => -2 * x },
  thread: { name: "a thread, 2 (1 − cos x)", v: (x: number) => 2 * (1 - Math.cos(x)), push: (x: number) => -2 * Math.sin(x) },
  flat: { name: "flat at the bottom, x⁴ : 4", v: (x: number) => x ** 4 / 4, push: (x: number) => -(x ** 3) },
  corner: { name: "a corner, 2 |x|", v: (x: number) => 2 * Math.abs(x), push: (x: number) => -2 * Math.sign(x) },
};
const WIDE = 1.6;
const END = 14;
const STEP = 0.005;

/** The places of a body that is let go at the distance a, one for each step of time. */
export function track(push: (x: number) => number, a: number) {
  const out = [a];
  let x = a;
  let v = 0;
  for (let i = 1; i <= END / STEP; i++) {
    v += (push(x) * STEP) / 2;
    x += v * STEP;
    v += (push(x) * STEP) / 2;
    out.push(x);
  }
  return out;
}

/** Two bodies in the same landscape, let go together at different heights. */
export function Returns({ state, onChange }: { state?: Partial<ReturnsState>; onChange?: (s: ReturnsState) => void }) {
  const [own, setOwn] = useState<ReturnsState>({ ...RETURNS, ...state });
  const clock = useClock(END);
  const land = LANDS[own.land];
  const tracks = useMemo(() => [track(LANDS[own.land].push, WIDE), track(LANDS[own.land].push, own.narrow)], [own.land, own.narrow]);
  const set = (s: Partial<ReturnsState>) => {
    clock.stop();
    const next = { ...own, ...s };
    setOwn(next);
    onChange?.(next);
  };
  const X = (x: number) => 150 + x * 74;
  const Y = (x: number) => 122 - land.v(x) * 26;
  const i = Math.min(Math.round((clock.t ?? 0) / STEP), tracks[0].length - 1);
  const ground: string[] = [];
  for (let x = -1.85; x <= 1.851; x += 0.05) ground.push(`${X(x).toFixed(1)} ${Y(x).toFixed(1)}`);
  const T = (k: number) => 10 + (k * STEP * 280) / END;
  const line = (tr: number[], n: number) =>
    tr
      .slice(0, n + 1)
      .filter((_, k) => k % 8 === 0)
      .map((x, k) => `${T(k * 8).toFixed(1)} ${(186 - x * 22).toFixed(1)}`)
      .join("L");
  return (
    <div className="motion" data-study="">
      <div className="motion__set">
        <label>
          the landscape
          <select value={own.land} onChange={(e) => set({ land: e.target.value as ReturnsState["land"] })}>
            {Object.entries(LANDS).map(([k, l]) => (
              <option key={k} value={k}>
                {l.name}
              </option>
            ))}
          </select>
        </label>
        <label className="motion__slide">
          <span>width of the narrow swing: {own.narrow.toFixed(1)}</span>
          <input type="range" min={0.2} max={1.6} step={0.1} value={own.narrow} onChange={(e) => set({ narrow: Number(e.target.value) })} />
        </label>
      </div>
      <svg viewBox="0 0 300 232" className="fig" role="img" aria-label="Two bodies that move to and fro in a valley, and below their places as time goes on">
        <path className="l" d={`M${ground.join("L")}`} />
        <circle className="a" cx={X(tracks[0][i])} cy={Y(tracks[0][i]) - 6} r={6} />
        <circle className="b" cx={X(tracks[1][i])} cy={Y(tracks[1][i]) - 6} r={6} />
        <path className="h" d="M10 186H290" />
        <path className="h" opacity={0.6} d={`M${line(tracks[0], tracks[0].length)}`} />
        <path className="h" opacity={0.6} d={`M${line(tracks[1], tracks[1].length)}`} />
        {i > 8 && (
          <>
            <path className="l" d={`M${line(tracks[0], i)}`} />
            <path className="x" d={`M${line(tracks[1], i)}`} />
          </>
        )}
      </svg>
      <p className="motion__do">
        <button type="button" onClick={clock.start} disabled={clock.running}>
          Let go
        </button>
        <span>The dark one is let go at the distance 1.6 from the bottom. Below you see both places as time goes on, the narrow swing in red. Do they cross the middle together?</span>
      </p>
    </div>
  );
}
