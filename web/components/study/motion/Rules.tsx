"use client";

import { useState } from "react";
import { say, useClock } from "./clock";

export interface RulesState {
  rule: keyof typeof RULES;
  from: number;
}
export const RULES_FIRST: RulesState = { rule: "square", from: 0.5 };

interface Rule {
  name: string;
  rate: (x: number) => number;
  /** The state at the time t, from the beginning a. */
  at: (a: number, t: number) => number;
  /** The time at which the future ends, if it ends. The empty bucket has a future: it stays empty. */
  last?: (a: number) => number;
  end: (a: number) => string;
  rests: number[];
}
const RULES = {
  square: {
    name: "x²",
    rate: (x) => x * x,
    at: (a, t) => a / (1 - a * t),
    last: (a) => 1 / a,
    end: (a) => `The last day is at t = ${say(1 / a, 2)}.`,
    rests: [0],
  },
  same: {
    name: "x",
    rate: (x) => x,
    at: (a, t) => a * Math.exp(t),
    end: () => "It grows beyond every bound, and is finite at every time.",
    rests: [0],
  },
  room: {
    name: "x (1 − x)",
    rate: (x) => x * (1 - x),
    at: (a, t) => a / (a + (1 - a) * Math.exp(-t)),
    end: (a) => (Math.abs(a - 1) < 1e-9 ? "It rests." : "It approaches 1 and never arrives."),
    rests: [0, 1],
  },
  bucket: {
    name: "−2√x",
    rate: (x) => -2 * Math.sqrt(x),
    at: (a, t) => Math.max(0, Math.sqrt(a) - t) ** 2,
    end: (a) => `It arrives at 0 at t = ${say(Math.sqrt(a), 2)}, and then rests.`,
    rests: [0],
  },
} satisfies Record<string, Rule>;

const END = 4;
const TOP = 3;
const X = (t: number) => 74 + t * 54;
const Y = (x: number) => 196 - x * 60;

/** A rule for the rate and a beginning: the line of states with its arrows, and the motion. */
export function Rules({ state, onChange }: { state?: Partial<RulesState>; onChange?: (s: RulesState) => void }) {
  const [own, setOwn] = useState<RulesState>({ ...RULES_FIRST, ...state });
  const clock = useClock(END);
  const rule: Rule = RULES[own.rule];
  const a = own.from;
  const set = (s: Partial<RulesState>) => {
    clock.stop();
    const next = { ...own, ...s };
    setOwn(next);
    onChange?.(next);
  };
  const last = rule.last?.(a) ?? Infinity;
  const points: string[] = [];
  for (let t = 0; t <= END && t < last; t += 0.02) {
    const x = rule.at(a, t);
    if (x > TOP + 0.05) break;
    points.push(`${X(t).toFixed(1)} ${Y(x).toFixed(1)}`);
  }
  const t = clock.t ?? 0;
  const now = t < last ? rule.at(a, t) : Infinity;
  const arrows = [0.25, 0.75, 1.25, 1.75, 2.25, 2.75].filter((x) => Math.abs(rule.rate(x)) > 0.01);
  return (
    <div className="motion" data-study="">
      <div className="motion__set">
        <label>
          the rate is
          <select value={own.rule} onChange={(e) => set({ rule: e.target.value as RulesState["rule"] })}>
            {Object.entries(RULES).map(([k, r]) => (
              <option key={k} value={k}>
                {r.name}
              </option>
            ))}
          </select>
        </label>
        <label className="motion__slide">
          <span>begin at {say(a, 2)}</span>
          <input type="range" min={0.05} max={2.5} step={0.05} value={a} onChange={(e) => set({ from: Number(e.target.value) })} />
        </label>
      </div>
      <svg viewBox="0 0 300 222" className="fig" role="img" aria-label="On the left the line of states with an arrow for the rate at each place, on the right the state as time goes on">
        <path className="l" d={`M34 ${Y(0)}V${Y(TOP)}`} />
        {arrows.map((x) => {
          const up = rule.rate(x) > 0 ? -1 : 1;
          const long = Math.min(26, 5 + 3 * Math.abs(rule.rate(x)));
          const y = Y(x) - (up * long) / 2;
          return <path key={x} className="h" style={{ strokeWidth: 1.6 }} d={`M48 ${y}v${up * long}m-3.5 ${-up * 4.5}l3.5 ${up * 4.5}l3.5 ${-up * 4.5}`} />;
        })}
        {rule.rests.map((x) => (
          <circle key={x} className={own.rule === "bucket" || x === 1 ? "b" : "c"} cx={34} cy={Y(x)} r={4.5} />
        ))}
        {[1, 2, 3].map((x) => (
          <text key={x} x={14} y={Y(x) + 5}>
            {x}
          </text>
        ))}
        <path className="h" d={`M${X(0)} ${Y(0)}H292M${X(0)} ${Y(0)}V${Y(TOP)}`} />
        {[1, 2, 3, 4].map((s) => (
          <text key={s} x={X(s)} y={Y(0) + 18} textAnchor="middle">
            {s}
          </text>
        ))}
        {last < END && own.rule === "square" && <path className="h" strokeDasharray="3 4" d={`M${X(last)} ${Y(0)}V${Y(TOP)}`} />}
        <path className="l" d={`M${points.join("L")}`} />
        {now <= TOP && (
          <>
            <circle className="a" cx={34} cy={Y(now)} r={5.5} />
            <circle className="a" cx={X(t)} cy={Y(now)} r={5.5} />
          </>
        )}
      </svg>
      <p className="motion__do">
        <button type="button" onClick={clock.start} disabled={clock.running}>
          Start
        </button>
        <span aria-live="polite">{rule.end(a)}</span>
      </p>
    </div>
  );
}
