"use client";

import { useMemo, useState } from "react";
import { Choose, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import "./own-steps.css";
import { money } from "./steps";

const NAMES = ["Euler", "Midpoint", "Four questions"];
const MOST = 15;
const X = (k: number) => 96 + k * 39.6;
/** From an error of 10^0.5 at the top down to 10^-11. All errors that occur here lie between, from 1.8 down to 4 · 10^-11. */
const Y = (e: number) => 20 + clamp(0.5 - Math.log10(Math.max(e, 1e-11)), 0, 11.5) * 24.4;
const spaced = (n: number) => String(n).replace(/\B(?=(\d{3})+(?!\d))/g, n > 9999 ? "\u202f" : "");

/** An error in words: as a decimal number, or as a power of ten. */
function Size({ e }: { e: number }) {
  if (e >= 0.001) return <>{dec(e, 4)}</>;
  if (e === 0) return <>0</>;
  const p = Math.floor(Math.log10(e));
  return (
    <>
      {dec(e / 10 ** p, 1)} · 10<sup>−{-p}</sup>
    </>
  );
}

/** Money that grows from 1 to e: the reader takes the method, the number of steps and the digits of the calculator, and sees where more steps begin to harm. */
export default function OwnSteps() {
  const [method, setMethod] = useState(0);
  const [digits, setDigits] = useState(6);
  const [k, setK] = useState(5);
  const errors = useMemo(() => NAMES.map((_, m) => Array.from({ length: MOST + 1 }, (_, i) => Math.abs(Math.E - money(m, 2 ** i, digits)))), [digits]);
  const mine = errors[method];
  const best = mine.indexOf(Math.min(...mine));
  const quotient = k < MOST && mine[k + 1] > 0 ? mine[k] / mine[k + 1] : null;
  const ideal = 2 ** [1, 2, 4][method];
  const good = quotient !== null && Math.abs(quotient / ideal - 1) < 0.25;
  return (
    <>
      <Choose names={NAMES} at={method} on={setMethod} label="Method" />
      <p>
        Take <Scrub value={k} min={0} max={MOST} px={20} show={(v) => spaced(2 ** v)} label="Number of steps, as a power of two" on={setK} /> {k ? "steps" : "step"}, with a calculator that keeps <Scrub value={digits} min={3} max={11} px={20} label="Digits of the calculator" on={setDigits} /> digits.
      </p>
      <svg viewBox="0 0 720 350" className="art" role="img" aria-label="The errors for all numbers of steps, for the three methods">
        {[0, 2, 4, 6, 8, 10].map((p) => (
          <g key={p}>
            <path className="guide" d={`M${X(0)} ${Y(10 ** -p)}H700`} />
            <text x={44} y={Y(10 ** -p) + 6} className="own-steps__scale">
              {p ? (
                <>
                  10
                  <tspan dy={-7} fontSize="0.7em">
                    −{p}
                  </tspan>
                </>
              ) : (
                "1"
              )}
            </text>
          </g>
        ))}
        {[0, 5, 10, 15].map((i) => (
          <text key={i} x={i === 15 ? 718 : X(i)} y={342} className="own-steps__scale" style={i === 15 ? { textAnchor: "end" } : undefined}>
            {spaced(2 ** i)}
          </text>
        ))}
        {errors.map((row, m) => (
          <path key={m} className={`hop ${m === method ? "hop-a" : ""}`} style={m === method ? { strokeWidth: 3 } : { stroke: "var(--ink-5)" }} d={`M${row.map((e, i) => `${X(i)} ${Y(e).toFixed(1)}`).join("L")}`} />
        ))}
        <circle cx={X(k)} cy={Y(mine[k])} r={8} className="dot-a" />
      </svg>
      <p className="lab">Each step to the right doubles the number of steps, and down is better. The pale lines are the other two methods.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">
          The error is <Size e={mine[k]} />.
        </p>
        <p>
          {k === MOST
            ? "Further to the right this picture does not go."
            : good
              ? `Twice as many steps would make it about ${ideal} times smaller. This is the order ${[1, 2, 4][method]} at work.`
              : quotient === 1
                ? "Here rounding is in charge. Twice as many steps would leave the error as it is."
                : quotient === null || quotient < 1
                  ? "Here rounding is in charge. Twice as many steps would make the error larger."
                  : quotient < ideal
                    ? `Twice as many steps would make it only ${dec(quotient, 2)} times smaller, and not ${ideal} times: either the steps are still too long, or rounding is felt.`
                    : `Twice as many steps would make it ${dec(quotient, 1)} times smaller, more than the ${ideal} times of the order ${[1, 2, 4][method]}. This is luck with the rounding.`}{" "}
          With these {digits} digits the smallest error on this line is <Size e={mine[best]} />. The fewest steps that reach it are {spaced(2 ** best)}.
        </p>
      </div>
    </>
  );
}
