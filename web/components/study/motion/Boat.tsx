"use client";

import { useState } from "react";
import { say, useClock } from "./clock";

export interface BoatState {
  m1: number;
  m2: number;
  v1: number;
  v2: number;
  /** Which part of the relative velocity comes back: 1 if nothing is lost, 0 if the bodies stick together. */
  e: number;
  boat: number;
}
export const BOAT: BoatState = { m1: 3, m2: 1, v1: 1, v2: -1, e: 1, boat: 0 };

/** The velocities after a collision on a line. */
export function after({ m1, m2, v1, v2, e }: BoatState): [number, number] {
  const c = (m1 * v1 + m2 * v2) / (m1 + m2);
  return [c - (e * m2 * (v1 - v2)) / (m1 + m2), c + (e * m1 * (v1 - v2)) / (m1 + m2)];
}

/** A collision on a line, described from a boat that the reader steers. */
export function Boat({ state, onChange }: { state?: Partial<BoatState>; onChange?: (s: BoatState) => void }) {
  const [own, setOwn] = useState<BoatState>({ ...BOAT, ...state });
  const clock = useClock(4);
  const { m1, m2, v1, v2, e, boat } = own;
  const set = (s: Partial<BoatState>) => {
    const next = { ...own, ...s };
    if (!("boat" in s)) clock.stop();
    setOwn(next);
    onChange?.(next);
  };
  const meet = v1 > v2;
  const [a1, a2] = meet ? after(own) : [v1, v2];
  const before = [v1 - boat, v2 - boat];
  const later = [a1 - boat, a2 - boat];
  const m = [m1, m2];
  const sum = (f: (m: number, v: number) => number, v: number[]) => f(m[0], v[0]) + f(m[1], v[1]);
  const LINES: [string, (m: number, v: number) => number][] = [
    ["momentum, Σ m v", (q, v) => q * v],
    ["amount of motion, Σ m |v|", (q, v) => q * Math.abs(v)],
    ["energy, ½ Σ m v²", (q, v) => (q * v * v) / 2],
  ];
  // They meet at the time 2, at the place where the boat then is.
  const s = (clock.t ?? 0) - 2;
  const r = [m1, m2].map((q) => 6 + 3.2 * Math.cbrt(q));
  const v = s < 0 ? before : later;
  const at = [150 + s * v[0] * 22 - r[0], 150 + s * v[1] * 22 + r[1]];
  const mass = (k: "m1" | "m2", name: string) => (
    <label>
      {name}
      <select value={own[k]} onChange={(q) => set({ [k]: Number(q.target.value) })}>
        {[1, 2, 3, 5, 10].map((q) => (
          <option key={q}>{q}</option>
        ))}
      </select>
    </label>
  );
  const slide = (k: "v1" | "v2" | "boat", name: string) => (
    <label className="motion__slide">
      <span>
        {name}: <b>{say(own[k])}</b>
      </span>
      <input type="range" min={-3} max={3} step={0.5} value={own[k]} onChange={(q) => set({ [k]: Number(q.target.value) })} />
    </label>
  );
  return (
    <div className="motion" data-study="">
      <div className="motion__set">
        {mass("m1", "left mass")}
        {mass("m2", "right mass")}
        <label>
          they
          <select value={e} onChange={(q) => set({ e: Number(q.target.value) })}>
            <option value={1}>lose nothing</option>
            <option value={0.5}>come back with half the relative speed</option>
            <option value={0}>stick together</option>
          </select>
        </label>
      </div>
      <div className="motion__slides">
        {slide("v1", "left velocity, from the bank")}
        {slide("v2", "right velocity, from the bank")}
        {slide("boat", "velocity of your boat")}
      </div>
      <svg viewBox="0 0 300 64" className="fig" role="img" aria-label="The two bodies as seen from the boat">
        <path className="l" d="M2 52H298" />
        {Array.from({ length: 15 }, (_, i) => {
          const x = (((i * 22 - s * boat * 22) % 330) + 330) % 330;
          return x > 8 && x < 298 && <path key={i} className="h" d={`M${x} 52l-5 7`} />;
        })}
        <circle className="a" cx={at[0]} cy={52 - r[0]} r={r[0]} />
        <circle className="b" cx={at[1]} cy={52 - r[1]} r={r[1]} />
      </svg>
      <p className="motion__do">
        <button type="button" onClick={clock.start} disabled={!meet || clock.running}>
          Let them collide
        </button>
        <span>{meet ? "You see it from your boat. The strokes under the line are fixed to the bank." : "The left one must be faster than the right one. Otherwise they do not meet."}</span>
      </p>
      <table className="motion__table">
        <thead>
          <tr>
            <th scope="col">from your boat</th>
            <th scope="col">before</th>
            <th scope="col">after</th>
          </tr>
        </thead>
        <tbody>
          <tr>
            <th scope="row">velocities</th>
            <td>{before.map((q) => say(q, 2)).join(", ")}</td>
            <td>{later.map((q) => say(q, 2)).join(", ")}</td>
          </tr>
          {LINES.map(([name, f]) => {
            const kept = Math.abs(sum(f, before) - sum(f, later)) < 1e-9;
            return (
              <tr key={name} data-kept={kept || undefined}>
                <th scope="row">{name}</th>
                <td>{say(sum(f, before), 2)}</td>
                <td>
                  {say(sum(f, later), 2)}
                  <small>{kept ? " the same" : ` changed by ${say(sum(f, later) - sum(f, before), 2)}`}</small>
                </td>
              </tr>
            );
          })}
        </tbody>
      </table>
    </div>
  );
}
