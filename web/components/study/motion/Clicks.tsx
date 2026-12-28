"use client";

import { useEffect, useRef, useState } from "react";
import { say, useClock } from "./clock";

const THREADS = { squares: [10, 40, 90, 160], even: [40, 80, 120, 160] } as const;
const PULL = { Earth: 9.8, Moon: 1.62 } as const;
const POWERS = [1.5, 2, 3];
export interface ClicksState {
  thread: keyof typeof THREADS;
  where: keyof typeof PULL;
  power: number;
}
export const CLICKS: ClicksState = { thread: "squares", where: "Earth", power: 2 };

/** When a nut arrives that was h centimetres up, if the way were proportional to t^p. The top nut always takes the time of the true fall. */
export const arrival = (h: number, g: number, p: number) => Math.sqrt((2 * 1.6) / g) * (h / 160) ** (1 / p);

/** Nuts on a thread that is let go, and the sound of their arrival. */
export function Clicks({ state, onChange }: { state?: Partial<ClicksState>; onChange?: (s: ClicksState) => void }) {
  const [own, setOwn] = useState<ClicksState>({ ...CLICKS, ...state });
  const heights = THREADS[own.thread];
  const times = heights.map((h) => arrival(h, PULL[own.where], own.power));
  const last = times[times.length - 1];
  const sound = useRef<AudioContext | null>(null);
  const coming = useRef<OscillatorNode[]>([]);
  const clock = useClock(last + 0.25);
  /** Clicks that were given to the sound card and have not sounded yet belong to a fall that no longer goes on. */
  const hush = () => {
    for (const o of coming.current) o.disconnect();
    coming.current = [];
  };
  useEffect(() => hush, []);
  const set = (s: Partial<ClicksState>) => {
    clock.stop();
    hush();
    const next = { ...own, ...s };
    setOwn(next);
    onChange?.(next);
  };
  const go = () => {
    // The clicks are given to the sound card beforehand: a drawing that stutters must not make them uneven.
    const ac = (sound.current ??= new AudioContext());
    void ac.resume();
    hush();
    const base = ac.currentTime + 0.02;
    for (const t of times) {
      const o = ac.createOscillator();
      const g = ac.createGain();
      const at = base + t;
      o.frequency.value = 1900;
      g.gain.setValueAtTime(0.0001, at);
      g.gain.exponentialRampToValueAtTime(0.35, at + 0.002);
      g.gain.exponentialRampToValueAtTime(0.0001, at + 0.045);
      o.connect(g).connect(ac.destination);
      o.start(at);
      o.stop(at + 0.05);
      coming.current.push(o);
    }
    clock.start();
  };
  const t = clock.t ?? 0;
  const fallen = 160 * Math.min(1, t / last) ** own.power;
  const y = (h: number) => 188 - h;
  const x = (s: number) => 112 + (s / last) * 166;
  const gaps = times.map((s, i) => s - (i ? times[i - 1] : 0));
  return (
    <div className="motion" data-study="">
      <div className="motion__set">
        <label>
          nuts at
          <select value={own.thread} onChange={(e) => set({ thread: e.target.value as ClicksState["thread"] })}>
            <option value="squares">10, 40, 90, 160 cm</option>
            <option value="even">40, 80, 120, 160 cm</option>
          </select>
        </label>
        <label>
          on the
          <select value={own.where} onChange={(e) => set({ where: e.target.value as ClicksState["where"] })}>
            <option>Earth</option>
            <option>Moon</option>
          </select>
        </label>
        <label>
          if the way were a constant times
          <select value={own.power} onChange={(e) => set({ power: Number(e.target.value) })}>
            {POWERS.map((p) => (
              <option key={p} value={p}>
                {p === 2 ? "t², as it is" : p === 3 ? "t³" : "t to the power 1.5"}
              </option>
            ))}
          </select>
        </label>
      </div>
      <svg viewBox="0 0 300 212" className="fig" role="img" aria-label="A thread with nuts above a tray, and a line of time with the clicks">
        <path className="l" d={`M44 ${y(Math.max(0, 172 - fallen))}V${y(0)}`} />
        {heights.map((h, i) => (
          <circle key={h} className={t >= times[i] ? "b" : "a"} cx={t >= times[i] ? 30 - i * 7 : 44} cy={y(Math.max(0, h - fallen))} r={5} />
        ))}
        <circle className="a" cx={44} cy={y(0)} r={5} />
        <path className="l" d="M4 194H84" />
        {heights.map((h) => (
          <text key={h} x={58} y={y(h) + 4}>
            {h}
          </text>
        ))}
        <path className="h" d="M112 120H290" />
        {times.map((s, i) => (
          <g key={i} opacity={clock.t !== null && t >= s ? 1 : 0.22}>
            <path className="l" style={{ strokeWidth: 3 }} d={`M${x(s)} 96V120`} />
            <text x={(x(s) + x(s - gaps[i])) / 2} y={90} textAnchor="middle">
              {say(gaps[i], 2)}
            </text>
          </g>
        ))}
        {clock.t !== null && <path className="x" d={`M${x(Math.min(t, last))} 100V126`} />}
        <text x={112} y={146}>
          seconds to the first click,
        </text>
        <text x={112} y={162}>
          and from click to click
        </text>
      </svg>
      <p className="motion__do">
        <button type="button" onClick={go} disabled={clock.running}>
          Let go
        </button>
        <span>You will hear one click for each of the four raised nuts. The sound is made by the page. On your floor the nuts make it themselves.</span>
      </p>
    </div>
  );
}
