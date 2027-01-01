"use client";

import { Choose, Scrub, kept } from "../kit";
import { mod } from "../nt-division/whole";
import { Axes, Dots, to } from "./parts";
import { primes, smallPair } from "./prime";
import "./whole.css";

const LIST = primes(101);
const own = kept({ p: 29 });
const GIVEN = [29, 97, 19, 2];

/** A prime of the reader's own: the points (x, y) with x = ay modulo p, a² = -1, and the small pair among them. */
export default function SmallPair() {
  const { p } = own.use();
  const { a, s, pairs } = smallPair(p);
  const U = 200 / (Math.ceil(Math.sqrt(2 * p)) + 0.5);
  const w = Math.floor(220 / U);
  const at = (v: number) => to(v * U);
  const [x, y] = pairs ? [pairs[0][0] - pairs[1][0], pairs[0][1] - pairs[1][1]] : [0, 0];
  return (
    <>
      <p>
        Your prime number is <Scrub value={LIST.indexOf(p)} min={0} max={LIST.length - 1} px={16} label="The prime number" show={(i) => LIST[i]} on={(i) => own.set({ p: LIST[i] })} />.
      </p>
      <Choose names={GIVEN.map(String)} at={GIVEN.indexOf(p)} on={(i) => own.set({ p: GIVEN[i] })} label="A prime number to begin with" />
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label={a ? `The points with x = ${a} y modulo ${p}, and the circle with x² + y² = ${p}` : `The points with x² + y² divisible by ${p}`}>
          <Axes />
          {a !== null && <rect x="230" y={230 - at(s)} width={at(s)} height={at(s)} className="nt-cell nt-cell--small" />}
          <circle cx="230" cy="230" r={at(Math.sqrt(p))} className="nt-ring" />
          <Dots sx={U} w={w} h={w} r={p > 60 ? 3 : 4} on={(u, v) => (a === null ? !mod(u, p) && !mod(v, p) : mod(u - a * v, p) === 0)} />
          {pairs?.map(([u, v]) => (
            <circle key={`${u} ${v}`} cx={230 + at(u)} cy={230 - at(v)} r={8} className="dot-b" />
          ))}
          {pairs && <path className="nt-side" d={`M${230 + at(pairs[0][0])} ${230 - at(pairs[0][1])}L${230 + at(pairs[1][0])} ${230 - at(pairs[1][1])}`} />}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p className="big">
            {pairs ? (
              <>
                {p} = {Math.abs(x)}² + {Math.abs(y)}².
              </>
            ) : (
              `Modulo ${p} there is no i.`
            )}
          </p>
          {a === null || !pairs ? (
            <p>
              {p} leaves the remainder 3 modulo 4. If x² + y² is divisible by {p}, then so are x and y. So near 0 the point 0 is alone, and nothing meets the circle.
            </p>
          ) : (
            <>
              <p>
                Modulo {p} the number {a} is an i: {a}² + 1 = {a * a + 1} is {a * a + 1 === p ? `${p} itself` : `${(a * a + 1) / p} · ${p}`}. The dark points are the x + yi with x ≡ {a === 1 ? "" : a}y.
              </p>
              <p>
                In the grey square there are {s + 1} · {s + 1} = {(s + 1) ** 2} pairs, more than the {p} remainders. So two pairs share a remainder, for example ({pairs[0].join(", ")}) and ({pairs[1].join(", ")}). Their difference is ({[x, y].map((v) => (v < 0 ? `−${-v}` : v)).join(", ")}).
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
