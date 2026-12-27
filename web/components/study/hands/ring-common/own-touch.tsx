"use client";

import { Scrub, kept, signed } from "../kit";
import { text } from "../ring-factoring/polynomials";
import { Choose, Say, Up } from "../ring-shared/parts";
import { discriminant } from "./divisor";
import "../ring-circle/circle.css";

const own = kept({ p: -3, q: 1 });
const GIVEN = [
  { name: "X³ − 3X + 1", p: -3, q: 1 },
  { name: "X³ − 3X + 2", p: -3, q: 2 },
  { name: "X³ − 3X + 3", p: -3, q: 3 },
  { name: "X³", p: 0, q: 0 },
];
const [W, H] = [360, 300];
const X = (x: number) => W / 2 + x * 40;
const Y = (y: number) => H / 2 - y * 5;

/** The graph of X³ + pX + q, and the one number that tells when it only touches the axis. */
export default function OwnTouch() {
  const { p, q } = own.use();
  const at = (x: number) => x ** 3 + p * x + q;
  const d = discriminant(p, q);
  const line = Array.from({ length: 181 }, (_, i) => -4.5 + i / 20).map((x) => `${X(x).toFixed(1)} ${Math.min(2000, Math.max(-2000, Y(at(x)))).toFixed(1)}`);
  const twice = d === 0 && p ? (-3 * q) / (2 * p) : 0;
  const f = [q, p, 0, 1];
  return (
    <Up>
      <p>
        <i>X</i>³ + <Scrub value={p} min={-9} max={6} px={18} label="The coefficient p" on={(v) => own.set({ p: v })} /> <i>X</i> + <Scrub value={q} min={-20} max={20} px={12} label="The constant q" on={(v) => own.set({ q: v })} />
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.p === p && x.q === q)} on={(i) => own.set({ p: GIVEN[i].p, q: GIVEN[i].q })} label="A polynomial to begin with" />
      <div className="duo">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" style={{ overflow: "hidden" }} role="img" aria-label={`The graph of ${text(f)}`}>
          <path d={`M0 ${Y(0)}H${W}M${X(0)} 0V${H}`} className="axis" />
          <path d={`M${line.join("L")}`} className="chord-a" style={{ strokeWidth: 2.5 }} />
          {d === 0 && <circle cx={X(twice)} cy={Y(0)} r={12} className="chord-b" />}
        </svg>
        <Say high="13em">
          <p className="big">{d ? "It has no multiple root." : p ? `${signed(twice)} is a double root.` : "0 is a triple root."}</p>
          <p>
            The discriminant is −4 · {p < 0 ? `(${signed(p)})` : p}³ − 27 · {q < 0 ? `(${signed(q)})` : q}² = {signed(d)}.
          </p>
          <p>
            {d > 0
              ? "The graph crosses the axis at three places."
              : d < 0
                ? "The graph meets the axis at one place only. The two other roots are not real, and they are different."
                : p
                  ? `The graph touches the axis at ${signed(twice)} and crosses it at ${signed(-2 * twice)}.`
                  : "The graph meets the axis only at 0. It is flat there, and still it crosses the axis."}
          </p>
        </Say>
      </div>
    </Up>
  );
}
