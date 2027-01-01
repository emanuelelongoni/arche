"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { gcd } from "../nt-division/whole";
import { divide, lowest, period } from "./digits";
import "../nt-division/division.css";
import "./digits.css";

const own = kept({ g: 10, a: 7, b: 1, n: 4 });
const GIVEN = [
  { name: "7x = 1, base ten", g: 10, a: 7, b: 1 },
  { name: "x = −12, base ten", g: 10, a: 1, b: -12 },
  { name: "3x = 1, base five", g: 5, a: 3, b: 1 },
  { name: "4x = 6, base ten", g: 10, a: 4, b: 6 },
];
const FAR = 60;
/** A digit as it is written in a base of at most twelve. */
const sign = (d: number) => "0123456789AB"[d];

/** The equation ax = b, solved digit by digit from the right, in a base of the reader's own. */
export default function ToTheLeft() {
  const { g, a, b, n } = own.use();
  const low = lowest(b, a); // b/a in lowest terms, with the sign above
  const [num, den] = low.b < 0 ? [-low.a, -low.b] : [low.a, low.b];
  const block = gcd(den, g);
  const s = block === 1 ? divide(den, num, g, FAR) : null;
  const rep = s && period(s.digits);
  const left = s ? s.digits.slice(0, n) : [];
  const x = left.reduce((v, d, i) => v + d * g ** i, 0);
  const whole = den === 1;
  return (
    <>
      <p>
        Solve <Scrub value={a} min={1} max={12} px={20} label="The factor" on={(v) => own.set({ a: v })} /> · <i>x</i> = <Scrub value={b} min={-20} max={20} px={12} label="The right side" on={(v) => own.set({ b: v })} /> in base <Scrub value={g} min={2} max={12} px={20} label="The base" on={(v) => own.set({ g: v })} />, and look at the last <Scrub value={n} min={1} max={8} px={26} label="How many digits" on={(v) => own.set({ n: v })} /> {n === 1 ? "digit" : "digits"}.
      </p>
      <Choose names={GIVEN.map((e) => e.name)} at={GIVEN.findIndex((e) => e.g === g && e.a === a && e.b === b)} on={(i) => own.set({ g: GIVEN[i].g, a: GIVEN[i].a, b: GIVEN[i].b })} label="An equation to begin with" />
      <div className="duo">
        <div className="nt-keep" style={{ "--keep": "5em" } as React.CSSProperties}>
          <div className="nt-row" aria-label={s ? `The last ${n} digits: ${[...left].reverse().map(sign).join(" ")}` : "No digits"}>
            {s ? (
              <>
                <span>… {s.digits.slice(n, 14).reverse().map(sign).join(" ")}</span> <b>&nbsp;{[...left].reverse().map(sign).join(" ")}&nbsp;</b>
              </>
            ) : (
              <span>… ?</span>
            )}
          </div>
          {s && (
            <p style={{ marginTop: "0.6em" }}>
              Check: {a} · {x} = {signed(b)} {(a * x - b) / g ** n < 0 ? "−" : "+"} {Math.abs((a * x - b) / g ** n)} · {g}
              <sup>{n}</sup>
            </p>
          )}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14.2em" } as React.CSSProperties}>
          <p className="big">{!s ? "There is no such number." : whole ? `This is the integer ${signed(num)}.` : "There is exactly one, and it is no integer."}</p>
          <p>
            {!s
              ? `Without common factors the equation is ${den} · x = ${signed(num)}. In base ${g} the last digit of ${den} · x is a multiple of ${block}, and that of ${signed(num)} is not.`
              : whole
                ? num < 0
                  ? `From some place on every digit is ${sign(g - 1)}. No minus sign is needed.`
                  : "From some place on every digit is 0."
                : `${den} is coprime to ${g}, so each digit is forced by those to its right. From the ${rep!.start ? "" : "very "}${rep!.start ? `${rep!.start + 1}${rep!.start === 1 ? "nd" : rep!.start === 2 ? "rd" : "th"} digit` : "first digit"} on, counted from the right, ${rep!.length === 1 ? "one digit repeats" : `a block of ${rep!.length} digits repeats`}.`}
          </p>
          {g > 10 && s && <p>In this base the digit ten is written A{g > 11 ? ", and eleven B" : ""}.</p>}
        </div>
      </div>
    </>
  );
}
