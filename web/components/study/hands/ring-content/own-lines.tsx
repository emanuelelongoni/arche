"use client";

import { Scrub, kept } from "../kit";
import { Coefficients } from "../ring-factoring/coefficients";
import { inBrackets, text } from "../ring-factoring/polynomials";
import { Choose, Say, Up, and, count } from "../ring-shared/parts";
import { degree, split, zerosModulo } from "./products";
import "../ring-circle/circle.css";
import "./content.css";

const own = kept({ f: [36, 30, 6] });
const GIVEN = [
  { name: "from the text", f: [36, 30, 6] },
  { name: "X² + 1", f: [1, 0, 1] },
  { name: "2X² − 4", f: [-4, 0, 2] },
  { name: "X³ − 8", f: [-8, 0, 0, 1] },
];
const PRIMES = [2, 3, 5, 7, 11, 13];
const COLOUR = ["var(--canopy)", "var(--other)", "var(--ink)"];
const X = (i: number) => 38 + i * 56;
const Y = (r: number) => 232 - r * 17;

/** A polynomial of the reader's own, taken apart into prime numbers and polynomials, on the lines of the first prime numbers. */
export default function OwnLines() {
  const { f } = own.use();
  const n = degree(f);
  const { numbers, polys } = split(f);
  const kinds = [...new Map(polys.map((g) => [g.join(), g])).values()];
  const all = [...numbers.map(String), ...polys.map((g) => inBrackets(g))];
  const meet = PRIMES.flatMap((p) => kinds.flatMap((g, i) => kinds.slice(i + 1).flatMap((h) => zerosModulo(g, p).filter((x) => zerosModulo(h, p).includes(x)).map((x) => ({ p, x, g, h })))))[0];
  const single = all.length === 1;
  return (
    <Up>
      <p>
        Your own polynomial of degree <Scrub value={n} min={1} max={3} px={34} label="The degree" on={(to) => own.set({ f: Array.from({ length: to + 1 }, (_, i) => (i === to ? Math.max(1, f[Math.min(n, to)]) : i < n ? f[i] : 0)) })} />: <Coefficients f={f} min={-40} max={40} px={9} lead on={(to) => own.set({ f: to })} />
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.f.join() === f.join())} on={(i) => own.set({ f: GIVEN[i].f })} label="A polynomial to begin with" />
      <div className="primelines">
        <svg viewBox="0 0 356 276" className="art art--square" role="img" aria-label={`The lines ${and(PRIMES)}. ${kinds.map((g) => `${text(g)} is 0 ${and(PRIMES.flatMap((p) => zerosModulo(g, p).map((x) => `at ${x} modulo ${p}`))) || "nowhere"}`).join("; ")}`}>
          {PRIMES.map((p, i) => (
            <g key={p}>
              <path d={`M${X(i)} ${Y(-0.5)}V${Y(p - 0.5)}`} className={numbers.includes(p) ? "chord-a" : "axis"} style={{ strokeWidth: numbers.includes(p) ? 16 : 1.5, opacity: numbers.includes(p) ? 0.35 : 1 }} />
              {Array.from({ length: p }, (_, r) => (
                <circle key={r} cx={X(i)} cy={Y(r)} r={2.2} className="bar" opacity={0.4} />
              ))}
              {kinds.map((g, k) => zerosModulo(g, p).map((r) => <circle key={`${k} ${r}`} cx={X(i) + (k - (kinds.length - 1) / 2) * 12} cy={Y(r)} r={6} fill={COLOUR[k]} />))}
              <text x={X(i)} y={266} className="num--pale" textAnchor="middle">
                {p}
              </text>
            </g>
          ))}
        </svg>
        <Say high="13em">
          <p className="big">{single ? `${text(f)} cannot be split.` : `${text(f)} = ${all.join(" · ")}`}</p>
          <p>
            {count(numbers.length, "prime number")} and {count(polys.length, "polynomial")}.{numbers.some((p) => p <= 13) && " A broad line stands for a prime number that divides all coefficients."} The dots are zeros:
          </p>
          <ul style={{ listStyle: "none", padding: 0, margin: "0 0 0.8em" }}>
            {kinds.map((g, k) => (
              <li key={k}>
                <span aria-hidden="true" style={{ display: "inline-block", width: 12, height: 12, marginRight: 8, borderRadius: 6, background: COLOUR[k] }} />
                {text(g)}
                {PRIMES.every((p) => !zerosModulo(g, p).length) && ", which has no zero on these lines"}
              </li>
            ))}
          </ul>
          {meet && (
            <p>
              On the line {meet.p} both {text(meet.g)} and {text(meet.h)} are 0 at {meet.x}. Still they have no common factor.
            </p>
          )}
        </Say>
      </div>
    </Up>
  );
}
