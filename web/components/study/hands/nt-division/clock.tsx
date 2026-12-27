"use client";

import { Choose, Scrub, kept } from "../kit";
import { and, count } from "./parts";
import { gcd, mod, solutions, upTo } from "./whole";
import "./division.css";

const own = kept({ m: 12, c: 8, b: 4 });
const GIVEN = [
  { name: "times 8, twelve points", m: 12, c: 8, b: 4 },
  { name: "times 5, twelve points", m: 12, c: 5, b: 1 },
  { name: "times 3, seven points", m: 7, c: 3, b: 1 },
  { name: "times 0", m: 9, c: 0, b: 0 },
];
const [C, R] = [230, 168];
/** The point k of the clock with m points, at a distance r from the centre. */
const at = (k: number, m: number, r = R) => [C + r * Math.sin((2 * Math.PI * k) / m), C - r * Math.cos((2 * Math.PI * k) / m)].map((v) => Number(v.toFixed(1)));

/** The reader's own clock and factor: an arrow from each x to cx, and the solutions of cx = b for the point b that is touched. */
export default function Clock() {
  const { m, c, b } = own.use();
  const d = gcd(c, m);
  const x = solutions(c, b, m);
  const to = m / d;
  const put = (m: number, c: number) => own.set({ m, c: Math.min(c, m - 1), b: Math.min(b, m - 1) });
  return (
    <>
      <p>
        A clock with <Scrub value={m} min={1} max={18} px={20} label="The number of points" on={(v) => put(v, c)} /> {m === 1 ? "point" : "points"}, and an arrow from each <i>x</i> to <Scrub value={c} min={0} max={m - 1} px={20} label="The factor" on={(v) => put(m, v)} /> · <i>x</i>. Touch the point that you want to reach.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.m === m && g.c === c)} on={(i) => own.set(GIVEN[i])} label="A clock to begin with" />
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="group" aria-label={`Arrows from x to ${c} x on a clock with ${m} points`}>
          <circle cx={C} cy={C} r={R} className="guide" />
          {upTo(m).map((k) => {
            const y = mod(c * k, m);
            const on = y === b || undefined;
            const [p, q] = [at(k, m), at(y, m)];
            if (y === k) {
              const [u, v] = at(k, m, R - 26);
              return <circle key={k} cx={u} cy={v} r={15} className="nt-arrow" data-on={on} />;
            }
            const l = Math.hypot(q[0] - p[0], q[1] - p[1]);
            const [ex, ey] = [(q[0] - p[0]) / l, (q[1] - p[1]) / l];
            const pt = (f: number, s: number) => `${(p[0] + ex * f - ey * s).toFixed(1)} ${(p[1] + ey * f + ex * s).toFixed(1)}`;
            return <path key={k} className="nt-arrow" data-on={on} d={`M${pt(12, 0)}L${pt(l - 13, 0)}M${pt(l - 24, 6)}L${pt(l - 13, 0)}L${pt(l - 24, -6)}`} />;
          })}
          {upTo(m).map((k) => {
            const [u, v] = at(k, m);
            const [s, t] = at(k, m, R + 32);
            const choose = () => own.set({ b: k });
            return (
              <g key={k} className="nt-tap" role="button" tabIndex={0} aria-label={`Reach ${k}`} aria-pressed={k === b} onClick={choose} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), choose())}>
                <circle cx={u} cy={v} r={24} className="hit" />
                <circle cx={u} cy={v} r={9} className={k % d === 0 ? "dot-a" : "hole"} />
                {k === b && <circle cx={u} cy={v} r={15} className="nt-goal" />}
                <text x={s} y={t + 6} className={x.includes(k) ? "num--goal" : undefined}>
                  {k}
                </text>
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            {x.length ? (
              <>
                At {b} {x.length === 1 ? "arrives one arrow" : `arrive ${x.length} arrows`}, from {and(x)}.
              </>
            ) : (
              `No arrow arrives at ${b}.`
            )}
          </p>
          <p>
            {m === 1
              ? "Modulo 1 all integers are congruent. There is one point, and everything is 0."
              : d === 1
                ? `The greatest common divisor of ${c} and ${m} is 1. Nobody arrives twice, so every point is reached once.${m > 1 ? ` Also the point 1: on this clock ${c} has the inverse ${solutions(c, 1, m)[0]}.` : ""}`
                : `The greatest common divisor of ${c} and ${m} is ${d}. So the ${count(to, "multiple")} of ${d} on the clock ${to === 1 ? "is" : "are"} reached, ${d} times each, and the other points not at all.${to > 1 && x.length ? ` The solutions lie ${to} steps apart.` : ""}`}
          </p>
          {d > 1 && c > 0 && (
            <p>
              Here {c} has no inverse, and one may not cancel it: {c} · {to} and {c} · 0 are the same point, but {to} and 0 are not.
            </p>
          )}
        </div>
      </div>
    </>
  );
}
