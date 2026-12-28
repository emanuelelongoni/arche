"use client";

import { useRef } from "react";
import { Said } from "../ana-complex/plane";
import { Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { fourthPowers, PLACES } from "./cubic";
import "./shapes.css";

const own = kept({ a: 1, b: 6, found: [] as number[] });
const [A, LOW, HIGH] = [6, -8, 64];
const [X, U, Y, V] = [230, 33, 306, 4.4]; // (a, b) stands at (X + a U, Y - b V)
const x = (a: number) => X + a * U;
const y = (b: number) => +(Y - b * V).toFixed(1);

/** The curve 2(b - a²)² = a⁴ - 8a, on which the fourth powers have the sum 0: for a <= 0 and for a >= 2, two branches each. */
const branch = (from: number, to: number, sign: number) => {
  const w: string[] = [];
  for (let i = 0; i <= 80; i++) {
    const a = from + ((to - from) * i) / 80;
    const b = a * a + sign * Math.sqrt(Math.max(0, (a ** 4 - 8 * a) / 2));
    if (b <= HIGH + 2) w.push(`${x(a).toFixed(1)} ${y(b)}`);
  }
  return w;
};
const CURVE = [
  [...branch(-6, 0, -1), ...branch(-6, 0, 1).reverse()],
  [...branch(6, 2, -1), ...branch(2, 6, 1)],
];
const signed = (v: number) => dec(v, 0);
/** The cubic with the letters a and b filled in. */
const Cubic = ({ a, b, c }: { a: number; b: number; c: number }) => (
  <>
    X³{a !== 0 && ` ${a > 0 ? "−" : "+"} ${Math.abs(a) === 1 ? "" : Math.abs(a)}X²`}
    {b !== 0 && ` ${b < 0 ? "−" : "+"} ${Math.abs(b) === 1 ? "" : Math.abs(b)}X`} − {c}
  </>
);

/** The reader looks for integers a and b for which the fourth powers of the roots of X³ - aX² + bX - 2 have the sum 0. */
export default function Places() {
  const { a, b, found } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const put = (p: number, q: number) => {
    const [m, n] = [clamp(Math.round(p), -A, A), clamp(Math.round(q), LOW, HIGH)];
    if (m === a && n === b) return;
    const hit = PLACES.findIndex((o) => o.a === m && o.b === n);
    own.set({ a: m, b: n, found: hit < 0 || found.includes(hit) ? found : [...found, hit] });
  };
  const { sum, pairs } = fourthPowers(a, b);
  const here = PLACES.find((o) => o.a === a && o.b === b);
  return (
    <>
      <p>Pull the point to integers a and b. On the green curve the fourth powers of the three roots have the sum 0. How many points with integers lie on it?</p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 344" className="art art--square" role="group" aria-label="The plane of a and b, with the curve on which the fourth powers have the sum 0">
          <rect className="pl-fill" x={2} y={4} width={456} height={336} rx={14} />
          <path className="no-axis" d={`M14 ${y(0)}H446M${X} 14V330`} />
          {CURVE.map((w, i) => (
            <path key={i} className="no-curve" d={`M${w.join("L")}`} />
          ))}
          {found.map((k) => (
            <circle key={k} className="no-place no-place--hit" cx={x(PLACES[k].a)} cy={y(PLACES[k].b)} r={7} />
          ))}
          <text className="no-num" x={440} y={y(0) + 22}>
            a
          </text>
          <text className="no-num" x={X + 14} y={28}>
            b
          </text>
          <Grip svg={svg} x={x(a)} y={y(b)} now={b} min={LOW} max={HIGH} says={`a = ${signed(a)}, b = ${signed(b)}`} kind="a" label="The integers a and b" move={(p, q) => put((p - X) / U, (Y - q) / V)} nudge={(d, up) => (up ? put(a, b + d) : put(a + d, b))} />
        </svg>
        <Said tall="15em">
          <p>
            a = {signed(a)}, b = {signed(b)}
          </p>
          <p>
            The roots satisfy <Cubic a={a} b={b} c={2} />{"\u00a0=\u00a00"}, and their fourth powers <Cubic a={sum} b={pairs} c={16} />{"\u00a0=\u00a00"}.
          </p>
          {here ? (
            <p className="big">
              A place. The cube root of j would be {signed(here.gamma)}. {here.p ? `Here sits √−${here.p}.` : "But j is not 0, so nobody may sit here."}
            </p>
          ) : (
            <p className="big">The sum is {signed(sum)}. It must be 0.</p>
          )}
          <p>{found.length === 6 ? "All six are marked." : `Found so far: ${found.length} of 6.`}</p>
        </Said>
      </div>
      <div className="hands__acts">
        <button type="button" className="drill__link" onClick={() => own.set({ found: PLACES.map((_, k) => k) })}>
          show all six
        </button>
        <button type="button" className="drill__link" onClick={() => own.set({ a: 6, b: 11 })}>
          a near miss
        </button>
      </div>
    </>
  );
}
