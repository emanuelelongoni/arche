"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { Frac, and } from "../nt-division/parts";
import { gcd } from "../nt-division/whole";
import { exponents } from "./sizes";
import "./places.css";

const own = kept({ a: 96, b: 35 });
const GIVEN = [
  { name: <Frac a={96} b={35} />, a: 96, b: 35 },
  { name: "an integer", a: 60, b: 1 },
  { name: "a prime", a: 97, b: 1 },
  { name: "1", a: 1, b: 1 },
  { name: "0", a: 0, b: 1 },
];
const [W, MID, UNIT] = [600, 170, 24];

/** The sizes of a fraction of the reader's own at all places, as bars whose lengths add up to 0. */
export default function Balance() {
  const { a, b } = own.use();
  const d = gcd(a, b);
  const e = a ? exponents(a, b) : [];
  const usual = a / b;
  const bars = [{ name: "∞", log: a ? Math.log2(usual) : 0, says: null as null | [number, number] }, ...e.map((x) => ({ name: String(x.p), log: -x.v * Math.log2(x.p), says: [x.p, -x.v] as [number, number] }))];
  const step = Math.min(96, (W - 40) / bars.length);
  const x = (i: number) => W / 2 + (i - (bars.length - 1) / 2) * step;
  const [up, down] = [bars.filter((s) => s.log > 1e-12), bars.filter((s) => s.log < -1e-12)];
  return (
    <>
      <p>
        Take a fraction <Scrub value={a} min={0} max={400} px={5} label="The numerator" on={(v) => own.set({ a: v })} /> over <Scrub value={b} min={1} max={400} px={5} label="The denominator" on={(v) => own.set({ b: v })} />.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === a && g.b === b)} on={(i) => own.set({ a: GIVEN[i].a, b: GIVEN[i].b })} label="A fraction to begin with" />
      <div className="duo">
        <svg viewBox={`0 0 ${W} 380`} className="art" role="img" aria-label={a ? bars.map((s) => `at ${s.name} the logarithm ${s.log.toFixed(1)}`).join(", ") : "No bars"}>
          {a > 0 &&
            bars.map((s, i) => (
              <g key={s.name}>
                <rect className={s.log > 0 ? "nt-up" : "nt-down"} x={x(i) - 17} y={Number((MID - Math.max(0, s.log) * UNIT * 0.72).toFixed(1))} width={34} height={Number((Math.abs(s.log) * UNIT * 0.72).toFixed(1))} />
                <text x={x(i)} y={s.log > 0 ? MID + 26 : MID - 12} className="cap">
                  {s.name}
                </text>
              </g>
            ))}
          <path className="axis" d={`M10 ${MID}H${W - 10}`} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          {!a ? (
            <>
              <p className="big">0 has the size 0 at every place.</p>
              <p>Here the balance says nothing. It is the only fraction that is small everywhere.</p>
            </>
          ) : (
            <>
              <p className="big">
                {d > 1 ? (
                  <>
                    <Frac a={a} b={b} /> = <Frac a={a / d} b={b / d} />.{" "}
                  </>
                ) : null}
                {!up.length ? "The size is 1 everywhere." : <>Large at {and(up.map((s) => s.name))}, small at {and(down.map((s) => s.name))}.</>}
              </p>
              <p>
                The product of the sizes: <Frac a={a / d} b={b / d} />
                {e.map((s) => (
                  <span key={s.p}>
                    {" "}
                    · {s.p}
                    {-s.v !== 1 && <sup>{signed(-s.v)}</sup>}
                  </span>
                ))}{" "}
                = 1.
              </p>
              <p>
                The bars are the logarithms of the sizes. What stands above the line is as long as what hangs below it.{" "}
                {b / d === 1 && a / d > 1 && "At no prime is an integer large. So only the usual size can make up for the primes that divide it."}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
