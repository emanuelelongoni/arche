"use client";

import { useRef } from "react";
import { Grip, Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { Ideal } from "../ring-quadratic/ideal";
import { Lines } from "../ring-quadratic/lines";
import { GAUSS, euclid, inside, mod, power, primesTo, say, times, type Num } from "../ring-quadratic/ring";
import "../ring-quadratic/grid.css";

const PRIMES = primesTo(37);
/** The reader's prime number, a number z modulo it, and an ordinary number c. */
const own = kept({ p: 13, x: 4, y: 7, c: 2 });
const S = 440;

function World({ p, z: [x, y], a }: { p: number; z: Num; a: number | null }) {
  const n = mod(x * x + y * y, p);
  const back: Num = [x, mod(-y, p)];
  const name = say(GAUSS, [x, y]);
  const pair = a !== null && p > 2 && `Take i for ${a} and for −${a}: your number is the pair (${mod(x + y * a, p)}, ${mod(x - y * a, p)}).`;
  if (!x && !y)
    return (
      <>
        <p className="big">This is 0.</p>
        <p>{a === null ? "It is the only point without an inverse." : "There are others without an inverse: the hollow points."}</p>
      </>
    );
  if (!n)
    return (
      <>
        <p className="big">
          {p === 2 ? "(1 + i)² = 0." : `${inside(GAUSS, [x, y])} · ${inside(GAUSS, back)} = 0.`}
        </p>
        <p>
          {p === 2 ? "It is 2i, a multiple of 2. The two points that give 0 with each other have fallen together." : `For ${x}² + ${y}² = ${x * x + y * y} is a multiple of ${p}. Neither factor is 0, so ${p} does not stay prime.`} {pair} {pair && "One entry is 0."}
        </p>
      </>
    );
  const m = power(n, p - 2 || 1, p);
  const [u, v] = times(GAUSS, [m, 0], back);
  return (
    <>
      <p className="big">
        {name} has the inverse {say(GAUSS, [mod(u, p), mod(v, p)])}.
      </p>
      <p>
        {x}² + {y}² = {x * x + y * y}
        {x * x + y * y >= p && `, and this is ${n}`}. {n > 1 && `The inverse of ${n} is ${m}. `}
        {a === null ? `No remainder modulo ${p} has the square −1. So only 0 fails.` : pair}
      </p>
    </>
  );
}

function Factor({ p, c }: { p: number; c: number }) {
  if (p === 2)
    return (
      <>
        <p className="big">2 = 1² + 1².</p>
        <p>Here 1² + 1 = 2, and the circle goes through four points. They are 1 + i and its multiples by units.</p>
      </>
    );
  const [h, whole] = [(p - 1) / 2, (p - 1) % 4 === 0];
  const sign = power(c, h, p) === 1 ? 1 : -1;
  if (!whole)
    return (
      <>
        <p className="big">{p} stays prime, and the circle goes through no point.</p>
        <p>
          {c}
          <sup>{h}</sup> = {sign < 0 ? "−1" : 1} modulo {p}. But {h} is odd, so there is no half of it to take. And (−1)<sup>{h}</sup> = −1, so −1 is no square.
        </p>
      </>
    );
  if (sign === 1)
    return (
      <>
        <p className="big">
          {c} gives nothing. Take another <i>c</i>.
        </p>
        <p>
          {c}
          <sup>{h}</sup> = 1 modulo {p}, so {c} is a square there. Half of all <i>c</i> are of this kind. The other half have the power −1.
        </p>
      </>
    );
  const root = power(c, h / 2, p);
  const { lines, last } = euclid(GAUSS, [p, 0], [root, 1]);
  const [x, y] = last!.map(Math.abs);
  return (
    <>
      <p className="big">
        {p} = {x}² + {y}².
      </p>
      <p>
        {c}
        <sup>{h}</sup> = −1 modulo {p}. So <i>a</i> = {c}
        <sup>{h / 2}</sup> = {root} has the square −1. Euclid with {p} and {root} + i:
      </p>
      <Lines r={GAUSS} lines={lines} />
      <p>
        The large points are the ideal of {p} and {root} + i. The nearest ones to 0 lie on the circle.
      </p>
    </>
  );
}

/** One prime number in two parts of the text: the numbers x + yi modulo p (`world`), and the way from c to x² + y² (`factor`). */
export default function OwnPrime({ show = "world" }: { show?: "world" | "factor" }) {
  const { p, x, y, c } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const choose = (i: number) => {
    const q = PRIMES[i];
    own.set({ p: q, x: Math.min(x, q - 1), y: Math.min(y, q - 1), c: clamp(c, 1, q - 1) });
  };
  const put = (u: number, v: number) => own.set({ x: clamp(u, 0, p - 1), y: clamp(v, 0, p - 1) });
  const all = Array.from({ length: p }, (_, i) => i);
  const a = all.find((r) => (r * r + 1) % p === 0) ?? null;
  const D = (S - 40) / p;
  const at = (v: number) => 20 + D / 2 + v * D;
  const scrub = <Scrub value={PRIMES.indexOf(p)} min={0} max={PRIMES.length - 1} px={20} label="The prime number" show={(i) => PRIMES[i]} on={choose} />;
  if (show === "factor") {
    const root = p % 4 === 1 && power(c, (p - 1) / 2, p) !== 1 ? power(c, (p - 1) / 4, p) : p === 2 ? 1 : null;
    return (
      <>
        <p>
          Your prime number is {scrub}. Try <i>c</i> = <Scrub value={c} min={1} max={p - 1} px={20} label="The number c" on={(v) => own.set({ c: v })} />, and take its power with the exponent (<i>p</i> − 1)/2.
        </p>
        <div className="duo">
          <Ideal r={GAUSS} p={p} a={root} />
          <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
            <Factor p={p} c={c} />
          </div>
        </div>
      </>
    );
  }
  return (
    <>
      <p>
        The numbers <i>x</i> + <i>y</i>i modulo {scrub}. Pull the point to any of them.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${S} ${S}`} className="art art--square" role="group" aria-label={`${p * p} numbers. ${a === null ? "Each except 0 has an inverse." : "The hollow ones have no inverse."}`}>
          {all.map((v) => all.map((u) => <circle key={`${u},${v}`} cx={at(u)} cy={S - at(v)} r={Math.min(7, D * 0.3)} className={(u * u + v * v) % p ? "rq-dot" : "rq-zero"} />))}
          <Grip svg={svg} x={at(x)} y={S - at(y)} now={y * p + x} says={say(GAUSS, [x, y])} kind="a" label="A number modulo p" move={(u, v) => put(Math.round((u - 20) / D - 0.5), Math.round((S - v - 20) / D - 0.5))} nudge={(d, up) => put(x + (up ? 0 : d), y + (up ? d : 0))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <World p={p} z={[x, y]} a={a} />
        </div>
      </div>
    </>
  );
}
