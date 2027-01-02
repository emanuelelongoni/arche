"use client";

import { Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { Choose, Say, Up } from "../ring-shared/parts";
import { at, content, degree, divide, factor, inBrackets, isPrime, text, zeros, type Poly } from "./polynomials";
import "../ring-circle/circle.css";
import "./factoring.css";

/** The digits, the last one first. */
const own = kept<{ f: Poly }>({ f: [7, 2, 0, 2] });
const GIVEN = [2027, 121, 102, 222].map((n) => ({ n, f: [...String(n)].reverse().map(Number) }));
const [X0, Y0, S] = [170, 110, 16];

/** A number of the reader's own, read as a polynomial, with its zeros in the plane. */
export default function OwnDigits() {
  const { f } = own.use();
  const number = at(f, 10);
  const n = degree(f);
  const prime = isPrime(number);
  const c = content(f);
  const g = c > 1 ? [c] : factor(f);
  const rest = g && divide(f, g)!;
  const all = n ? zeros(f) : [];
  const near = Math.min(...all.map(([x, y]) => Math.hypot(x - 10, y)));
  const small = Array.from({ length: number }, (_, d) => d).find((d) => d > 1 && number % d === 0);
  return (
    <Up>
      <p>
        Your own number. Pull its digits:{" "}
        <span className="ownpoly">
          {f
            .map((d, i) => <Scrub key={i} value={d} min={i === n ? 1 : 0} max={9} px={16} label={`Digit ${n - i + 1}`} on={(v) => own.set({ f: f.map((x, k) => (k === i ? v : x)) })} />)
            .reverse()}
        </span>
      </p>
      <Choose names={GIVEN.map((x) => x.n)} at={GIVEN.findIndex((x) => x.n === number)} on={(i) => own.set({ f: GIVEN[i].f })} label="A number to begin with" />
      <p className="ringacts">
        <button type="button" disabled={n >= 4} onClick={() => own.set({ f: [1, ...f] })}>
          One digit more
        </button>
        <button type="button" disabled={n <= 1} onClick={() => own.set({ f: f.slice(1) })}>
          One digit less
        </button>
      </p>
      <div className="duo">
        <svg viewBox="0 0 370 220" className="art art--square" role="img" aria-label={`The zeros ${all.map(([x, y]) => `${x.toFixed(1)} ${y < 0 ? "−" : "+"} ${Math.abs(y).toFixed(1)}i`).join(", ")} and the circle of radius 1 around 10`}>
          <rect x={0} y={0} width={X0} height={220} fill="var(--moss)" fillOpacity={0.18} />
          <circle cx={X0} cy={Y0} r={4 * S} fill="var(--moss)" fillOpacity={0.18} />
          <path d={`M0 ${Y0}H370M${X0} 0V220`} className="axis" />
          <circle cx={X0 + 10 * S} cy={Y0} r={S} className="chord-b" />
          <text x={X0 + 10 * S} y={Y0 + 36} className="num--pale">
            10
          </text>
          {all.map(([x, y], i) => (
            <circle key={i} cx={(X0 + x * S).toFixed(1)} cy={(Y0 - y * S).toFixed(1)} r={6} className="bar" />
          ))}
        </svg>
        <Say high="13em">
          <p className="big">
            {text(f)} {g ? "is a product." : "is irreducible."}
          </p>
          {prime ? (
            <p>{number} is prime. So one factor would have the value 1 or −1 at 10. But the zero that is nearest to 10 is {dec(near, 1)} away, and this is more than 1.</p>
          ) : (
            <>
              <p>{number > 1 ? `${number} = ${small} · ${number / small!} is not prime. So the theorem says nothing.` : ""}</p>
              <p>
                {g
                  ? `Here ${text(f)} = ${inBrackets(g)} · ${inBrackets(rest!)}, and at 10 the factors are ${at(g, 10)} and ${at(rest!, 10)}.`
                  : "It is irreducible all the same. The number splits, and the polynomial does not."}
              </p>
            </>
          )}
        </Say>
      </div>
    </Up>
  );
}
