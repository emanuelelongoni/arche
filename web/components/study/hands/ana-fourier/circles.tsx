"use client";

import { Choose, kept, Scrub } from "../kit";
import { dec } from "../numbers";
import { measures, place } from "./more";
import { Say } from "./parts";

const N = [1, 2, 3, -1, -2];
const GIVEN = [
  { name: "an ellipse", r: [10, 0, 0, 3, 0] },
  { name: "three dents", r: [10, 0, 0, 0, 4] },
  { name: "a circle", r: [10, 0, 0, 0, 0] },
  { name: "twice round", r: [0, 7, 0, 0, 0] },
];
const own = kept({ r: GIVEN[0].r });

/** A closed curve made of five circular motions, with its length and its area. */
export default function Circles() {
  const { r } = own.use();
  const motions = N.map((n, i): [number, number] => [n, r[i] / 10]);
  const reach = Math.max(r.reduce((s, c) => s + c, 0) / 10, 0.2);
  const one = 140 / reach;
  const { L, A } = measures(motions);
  const point = r.every((c) => c === 0);
  /** The area, divided by π/100, is a whole number. So its sign is known without rounding. */
  const whole = r.reduce((s, c, i) => s + N[i] * c * c, 0);
  const round = !point && r.slice(1).every((c) => c === 0);
  const single = r.filter(Boolean).length === 1;
  const n = N[r.findIndex(Boolean)];
  const part = (400 * Math.PI * A) / (L * L);
  const percent = whole === 0 ? "0 %" : Math.abs(part) < 0.5 ? "nearly 0 %" : part >= 99.5 && !round ? "just below 100 %" : part <= -99.5 && !(single && n === -1) ? "just above −100 %" : `${dec(part, 0)} %`;
  return (
    <>
      <p>Five circular motions make a closed curve. Pull their radii. Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.r.every((c, i) => c === r[i]))} on={(i) => own.set({ r: GIVEN[i].r })} label="A curve to begin with" />
      <div className="duo">
        <svg viewBox="0 0 460 320" className="art art--square" role="img" aria-label="The closed curve">
          <path className="wv-t" d={`M${Array.from({ length: 361 }, (_, i) => place(motions, i / 360)).map(([x, y]) => `${(230 + one * x).toFixed(1)} ${(160 - one * y).toFixed(1)}`).join("L")}`} />
          {point && <circle className="wv-green" cx={230} cy={160} r={5} />}
        </svg>
        <Say tall="17em">
          <p>
            Radius of the motion
            {N.map((k, i) => (
              <span key={k} style={{ display: "block" }}>
                with <i>n</i> = {dec(k, 0)}: <Scrub value={r[i]} min={0} max={10} px={12} label={`Radius for n = ${k}`} show={(v) => dec(v / 10, 1)} on={(v) => own.set({ r: r.map((c, j) => (j === i ? v : c)) })} />
              </span>
            ))}
          </p>
          <p className="big">{point ? "The point stands still." : `4πA is ${percent} of L².`}</p>
          <p>
            {point
              ? "Length and area are 0."
              : round
                ? "A circle, once round counterclockwise. Nothing does better."
                : single
                  ? n < 0
                    ? "A circle, but run through clockwise. So the area counts as negative."
                    : `A circle, run through ${n} times. The area counts ${n} times, but L² has grown ${n * n} times.`
                  : whole === 0
                    ? "The areas with their signs cancel."
                    : whole < 0
                    ? "The clockwise motions win, and the area counts as negative."
                    : "It never passes 100 %, and only a circle that is run through once reaches it."}
          </p>
          {!point && (
            <p>
              Length <i>L</i> = {dec(L, 2)}, area <i>A</i> = {dec(whole && A, 2)}.
            </p>
          )}
        </Say>
      </div>
      <p className="lab">The drawing is scaled so that the curve fits in. The speed is not constant for most of these curves, so the length is the integral of the speed. Where the curve crosses itself, the area counts each part as often as the curve goes round it, and clockwise rounds with a minus sign.</p>
    </>
  );
}
