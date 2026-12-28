"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { Frac, One } from "../nt-division/parts";
import { PRIMES, lever, times } from "./sizes";
import "./places.css";

const own = kept({ e: [4, 0, -1, 0], n: 3 });
const GIVEN = [
  { name: <><Frac a={16} b={5} />, as above</>, e: [4, 0, -1, 0] },
  { name: "near 0 at 2 and 3, near 1 at 5 and 7", e: [1, 1, -1, -1] },
  { name: "2", e: [1, 0, 0, 0] },
  { name: "1", e: [0, 0, 0, 0] },
];
const power = (p: number, e: number) => (
  <>
    {p}
    {e !== 1 && <sup>{signed(e)}</sup>}
  </>
);

/** The trick c^n / (1 + c^n) with a c of the reader's own, and what becomes of it at five places. */
export default function Lever() {
  const { e, n } = own.use();
  const { a, b, rest } = lever(e, n);
  const c = PRIMES.reduce((v, p, i) => v * p ** e[i], 1);
  const one = e.every((x) => !x);
  const long = (v: bigint) => (v < 10n ** 9n ? String(v) : `${String(v).slice(0, 4)}…`);
  /** How near to 0 and to 1 the fraction is at a prime. */
  const at = (p: number, k: number) => {
    const [zero, first] = [times(a, p) - times(b, p), times(rest, p) - times(b, p)];
    return k > 0 ? <One>{power(p, -zero)} from 0</One> : k < 0 ? <One>{power(p, -first)} from 1</One> : <>no wish fulfilled</>;
  };
  const real = c === 1 ? "in the middle" : c > 1 ? <>{near(1 / (1 + c ** n))} from 1</> : <>{near(c ** n / (1 + c ** n))} from 0</>;
  return (
    <>
      <p>
        Build a number <i>c</i> ={" "}
        {PRIMES.map((p, i) => (
          <One key={p}>
            {i > 0 && " · "}
            {p}
            <sup>
              <Scrub value={e[i]} min={-6} max={6} px={18} label={`The exponent of ${p}`} on={(v) => own.set({ e: e.map((x, j) => (j === i ? v : x)) })} />
            </sup>
          </One>
        ))}{" "}
        and take the power <i>n</i> = <Scrub value={n} min={1} max={12} px={18} label="The power n" on={(v) => own.set({ n: v })} />.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.e.join() === e.join())} on={(i) => own.set({ e: GIVEN[i].e })} label="A number c to begin with" />
      <div className="duo">
        <div className="nt-places">
          <span data-head="">at</span>
          <span data-head="">size of c</span>
          <span data-head="">distance of x</span>
          <span>∞</span>
          <span>{usual(c, one)}</span>
          <span>
            <One>{real}</One>
          </span>
          {PRIMES.flatMap((p, i) => [
            <span key={p}>{p}</span>,
            <span key={`${p}c`}>{e[i] ? <One>{power(p, -e[i])}</One> : "1"}</span>,
            <span key={`${p}x`}>{at(p, e[i])}</span>,
          ])}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">
            x = <Frac a={long(a)} b={long(b)} />
          </p>
          <p>
            {one
              ? "The number 1 has the size 1 everywhere. So it pulls nowhere, and x is one half for every n."
              : c > 1 && e.every((x) => x >= 0)
                ? "Your c is large only in the usual sense. So x comes near 1 there, and near 0 at each prime that divides c."
                : c < 1 && e.every((x) => x <= 0)
                  ? "Your c is small only in the usual sense. So x comes near 0 there, and near 1 at each prime in the denominator."
                  : "Where c is large, x comes near 1. Where c is small, x comes near 0. Make n larger, and every wish is fulfilled better."}
          </p>
          <p>{e.some((x) => !x) && !one && "Where the size of c is exactly 1, the trick promises nothing."}</p>
        </div>
      </div>
    </>
  );
}
/** The usual size of c to three figures. Only the number 1 itself may show as 1. */
function usual(c: number, one: boolean) {
  if (c >= 1e5) return "large";
  if (c < 0.001) return "small";
  const v = Number(c.toPrecision(3));
  return v !== 1 || one ? v : c > 1 ? "just above 1" : "just below 1";
}
/** The usual distance in words: four places, or a power of ten if it is smaller. */
function near(v: number) {
  return v >= 0.0001 ? v.toFixed(4) : <>about {power(10, Math.round(Math.log10(v)))}</>;
}
