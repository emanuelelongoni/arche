"use client";

import { Fragment } from "react";
import { Scrub, kept, signed } from "../kit";
import { dec } from "../numbers";
import { Choose, Say, Up, count } from "../ring-shared/parts";
import { below, next, text, total, value, zerosOn } from "./conics";

const own = kept({ f: [1, 0, -1, -5, 5, 0], s: 6, seed: 2027, tests: 0, silent: 0 });
const GIVEN = [
  { name: "(X − Y)(X + Y − 5)", f: [1, 0, -1, -5, 5, 0], s: 6 },
  { name: "a circle", f: [1, 0, 1, 0, 0, -25], s: 10 },
  { name: "XY", f: [0, 1, 0, 0, 0, 0], s: 8 },
  { name: "X² − X, side 2", f: [1, 0, 0, -1, 0, 0], s: 2 },
];
const NAMES = ["X²", "XY", "Y²", "X", "Y", ""];

/** A polynomial in two letters of the reader's own, its zeros on a grid, and points thrown at random. */
export default function OwnRare() {
  const { f, s, seed, tests, silent } = own.use();
  const put = (to: Partial<{ f: number[]; s: number }>) => own.set({ ...to, tests: 0, silent: 0 });
  const zeros = zerosOn(f, s);
  const d = total(f);
  const step = 288 / s;
  const at = (i: number) => 16 + (i + 0.5) * step;
  // The point that was thrown last.
  const [x, y] = [below(seed, s), below(next(seed), s)];
  const hit = value(f, x, y);
  const toss = (k: number) => {
    let [now, quiet] = [seed, silent];
    for (let i = 0; i < k; i++) {
      now = next(next(now));
      if (!value(f, below(now, s), below(next(now), s))) quiet++;
    }
    own.set({ seed: now, tests: tests + k, silent: quiet });
  };
  return (
    <Up>
      <p className="ownpoly" style={{ lineHeight: 2.1 }}>
        <i>f</i> ={" "}
        {f.map((c, i) => (
          <Fragment key={i}>
            {i > 0 && " "}
            <span style={{ whiteSpace: "nowrap" }}>
              {i > 0 && "+ "}
              <Scrub value={c} min={i < 5 ? -9 : -60} max={i < 5 ? 9 : 60} px={i < 5 ? 20 : 8} label={NAMES[i] ? `Coefficient of ${NAMES[i]}` : "Constant term"} on={(v) => put({ f: f.map((x, k) => (k === i ? v : x)) })} /> <i>{NAMES[i]}</i>
            </span>
          </Fragment>
        ))}
        , on a grid with <Scrub value={s} min={1} max={12} px={20} label="The side of the grid" on={(v) => put({ s: v })} /> points on each side.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.s === s && g.f.join() === f.join())} on={(i) => put({ f: GIVEN[i].f, s: GIVEN[i].s })} label="A polynomial to begin with" />
      <div className="duo">
        <svg viewBox="0 0 320 320" className="art art--square" style={{ maxWidth: 360, margin: "0 auto" }} role="img" aria-label={`${zeros.length} zeros among ${s * s} points: ${zeros.map((z) => z.join(" ")).join(", ")}`}>
          {Array.from({ length: s * s }, (_, i) => [i % s, Math.floor(i / s)]).map(([a, b]) => {
            const zero = !value(f, a, b);
            return <circle key={`${a} ${b}`} cx={at(a)} cy={320 - at(b)} r={zero ? Math.min(10, step / 3) : 3.5} className="bar" opacity={zero ? 1 : 0.4} />;
          })}
          {tests > 0 && <circle cx={at(x)} cy={320 - at(y)} r={Math.min(16, step / 2.1)} fill="none" stroke="var(--other)" strokeWidth={3} />}
        </svg>
        <Say high="16em">
          <p className="big">{d < 0 ? "This is the polynomial 0. Every point is a zero." : `${count(zeros.length, "zero")} of ${count(s * s, "point")}. The bound is ${d} · ${s} = ${d * s}.`}</p>
          <p>
            {d < 0
              ? "The theorem does not speak of it."
              : d >= s
                ? `The degree is not smaller than the side, so the bound says nothing.${zeros.length === s * s ? ` And ${text(f)} is 0 at every point, though it is not the polynomial 0.` : ""}`
                : `A random point is a zero with a probability of ${dec(zeros.length / (s * s), 3)}, and at most ${dec(d / s, 3)}.`}
          </p>
          <p className="ringacts">
            <button type="button" onClick={() => toss(1)}>
              Take a random point
            </button>
            <button type="button" onClick={() => toss(100)}>
              Take a hundred
            </button>
          </p>
          <p>{!tests ? "" : tests === 1 ? `At (${x}, ${y}) the value is ${signed(hit)}. ${hit ? "So f is not the polynomial 0. This is certain." : "This test notices nothing."}` : `Of ${tests} tests ${silent} noticed nothing. The last one was (${x}, ${y}) with the value ${signed(hit)}.`}</p>
        </Say>
      </div>
    </Up>
  );
}
