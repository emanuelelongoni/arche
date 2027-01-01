"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { mod, upTo } from "../nt-division/whole";
import { One } from "../nt-division/parts";
import { Axes, plus, to } from "./parts";
import { ideal, primes, values } from "./prime";
import "./whole.css";

const LIST = primes(61);
const own = kept({ p: 7 });
const GIVEN = [7, 29, 11, 2, 5];
const R5 = Math.sqrt(5);

/** A prime number in the world of a + b√−5: the values that √−5 can have, the numbers of the ideal, and whether they are the multiples of one number. */
export default function Values() {
  const { p } = own.use();
  const r = values(p);
  const first = r.length ? r[0] : null;
  const [u, v] = first === null ? [[p, 0], [0, p]] : ideal(p, first);
  const single = first !== null && u[0] ** 2 + 5 * u[1] ** 2 === p;
  const far = Math.max(...[u, v, [u[0] + v[0], u[1] + v[1]]].map(([a, b]) => Math.max(Math.abs(a), Math.abs(b) * R5)));
  const U = 200 / Math.max(6, far * 1.05);
  const at = ([a, b]: number[]) => `${to(230 + a * U)} ${to(230 - b * R5 * U)}`;
  const [w, h] = [Math.floor(222 / U), Math.floor(222 / U / R5)];
  const small = U < 9;
  const inside = (a: number, b: number) => (first === null ? !mod(a, p) && !mod(b, p) : mod(a + b * first, p) === 0);
  const name = plus(u[0], u[1], "s");
  return (
    <>
      <p>
        Your prime number is <Scrub value={LIST.indexOf(p)} min={0} max={LIST.length - 1} px={18} label="The prime number" show={(i) => LIST[i]} on={(i) => own.set({ p: LIST[i] })} />, and s = √(−5).
      </p>
      <Choose names={GIVEN.map(String)} at={GIVEN.indexOf(p)} on={(i) => own.set({ p: GIVEN[i] })} label="A prime number to begin with" />
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label={first === null ? `The multiples of ${p} among the numbers a + bs` : `The numbers a + bs with a + ${first} b divisible by ${p}, and one cell`}>
          <Axes />
          <path className="nt-cell" d={`M230 230L${at(u)}L${at([u[0] + v[0], u[1] + v[1]])}L${at(v)}Z`} />
          {upTo(2 * w + 1).flatMap((i) =>
            upTo(2 * h + 1).map((j) => {
              const [a, b] = [i - w, j - h];
              const on = inside(a, b);
              return !on && small ? null : <circle key={`${a} ${b}`} cx={to(230 + a * U)} cy={to(230 - b * R5 * U)} r={on ? 5.4 : 2.4} className="nt-dot" data-on={on || undefined} />;
            }),
          )}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p className="big">
            {p} {first === null ? "is inert." : r.length === 1 ? "is ramified." : "splits."}
          </p>
          {first === null ? (
            <>
              <p>Modulo {p} no number has the square −5. So s has no value, and the multiples of {p} are already a prime ideal.</p>
              <p>
                It has {p}² = {p * p} cosets. Its cell is that of the whole grid, {p} times as long and {p} times as high.
              </p>
            </>
          ) : (
            <>
              <p>
                {r.length === 1 ? (
                  <>
                    Modulo {p} there is one value for s, namely {first}. So ({p}) is the square of one prime ideal.
                  </>
                ) : (
                  <>
                    Modulo {p} the values of s are {r[0]} and {r[1]}. The dark points belong to s = {r[0]}: here a + {r[0] === 1 ? "" : r[0]}b is divisible by {p}.
                  </>
                )}
              </p>
              <p>
                {single ? (
                  <>
                    The cell is a rectangle. The dark points are the multiples of one number, <One>{name}</One>, and {p} = {Math.abs(u[0])}² + 5 · {Math.abs(u[1])}².
                  </>
                ) : (
                  <>
                    No cell is a rectangle, and no number has just these multiples. Beside 0 the nearest dark points have the norm {signed(u[0] ** 2 + 5 * u[1] ** 2)}, not {p}.
                  </>
                )}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
