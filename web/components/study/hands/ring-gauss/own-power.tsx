"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { GAUSS, mod, norm, say, times, type Num } from "../ring-quadratic/ring";
import "../ring-quadratic/grid.css";

const PRIMES = [3, 5, 7, 11, 13, 2];
const S = 460;

/** The powers z, z², … up to the p-th walk over the board of the numbers modulo p. */
export default function OwnPower() {
  const [p, choose] = useState(7);
  const [z, put] = useState<Num>([1, 2]);
  const svg = useRef<SVGSVGElement>(null);
  // Remainders from −h to h, as in the picture beside the text. For p = 2 they are 0 and 1.
  const h = Math.floor(p / 2);
  const low = p === 2 ? 0 : -h;
  const small = ([x, y]: Num): Num => [mod(x - low, p) + low, mod(y - low, p) + low];
  const D = (S - 40) / p;
  const at = ([x, y]: Num) => [20 + (x - low + 0.5) * D, S - 20 - (y - low + 0.5) * D];
  const set = (x: number, y: number) => put([clamp(x, low, h), clamp(y, low, h)]);
  const powers: Num[] = [z];
  while (powers.length < p) powers.push(small(times(GAUSS, powers.at(-1)!, z)));
  const last = powers.at(-1)!;
  const all = Array.from({ length: p }, (_, i) => i + low);
  const name = say(GAUSS, z);
  const n = small([norm(GAUSS, z), 0])[0];
  const same = last.join() === z.join();
  const [ex, ey] = at(last);
  return (
    <>
      <Choose names={PRIMES.map((q) => `modulo ${q}`)} at={PRIMES.indexOf(p)} on={(i) => { const q = PRIMES[i]; const m = Math.floor(q / 2); choose(q); put([clamp(z[0], q === 2 ? 0 : -m, m), clamp(z[1], q === 2 ? 0 : -m, m)]); }} label="The prime number" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${S} ${S}`} className="art art--square" role="group" aria-label={`The powers of ${name}: ${powers.map((w) => say(GAUSS, w)).join(", ")}`}>
          <path className="guide" d={`M10 ${at([0, 0])[1]}H${S - 10}`} />
          {all.map((y) => all.map((x) => <circle key={`${x},${y}`} cx={at([x, y])[0]} cy={at([x, y])[1]} r={Math.min(5, D * 0.2)} className="rq-dot" />))}
          <path className="rq-path" d={`M${powers.map((w) => at(w).join(" ")).join("L")}`} />
          {powers.slice(1, -1).map((w, i) => (
            <circle key={i} cx={at(w)[0]} cy={at(w)[1]} r={5} className="rq-on" />
          ))}
          <circle cx={ex} cy={ey} r={14} className="rq-far" />
          <Grip svg={svg} x={at(z)[0]} y={at(z)[1]} now={(z[1] - low) * p + z[0] - low} says={name} kind="a" label="The number z" move={(x, y) => set(Math.round((x - 20) / D - 0.5) + low, Math.round((S - 20 - y) / D - 0.5) + low)} nudge={(d, up) => set(z[0] + (up ? 0 : d), z[1] + (up ? d : 0))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="lab">
            <i>z</i> = {name}, and the ring marks its power with the exponent {p}
          </p>
          <p className="big">
            {p === 2 ? `The square is ${say(GAUSS, last)}.` : !z[1] ? `${name} lies on the axis, and it comes back to itself.` : same ? "It comes back to itself." : "It ends at the mirror image."}
          </p>
          <p className="rq-lines">
            {powers.map((w) => say(GAUSS, w)).join(", ")}
          </p>
          <p>
            {p === 2
              ? "The number 2 is not odd, and the theorem says nothing here: (x + yi)² = x² − y² + 2xyi, and modulo 2 this is the ordinary number x + y."
              : !z[0] && !z[1]
                ? "All powers of 0 are 0."
                : p % 4 === 3
                  ? `One step further stands the norm, ${norm(GAUSS, z)}${n === norm(GAUSS, z) ? "" : `, and this is ${say(GAUSS, [n, 0])} modulo ${p}`}.`
                  : n
                    ? "One step before the end stood 1."
                    : `The norm of ${name} is 0 here, so it has no inverse and never comes to 1. It comes back all the same.`}
          </p>
        </div>
      </div>
    </>
  );
}
