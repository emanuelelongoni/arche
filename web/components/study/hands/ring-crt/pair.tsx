"use client";

import { Choose, Scrub, kept } from "../kit";
import { combine, euclid, gcd, lcm, minus, mod, upTo } from "../ring-quotient/integers";
import { meet, split } from "./remainders";
import "../ring-quotient/cells.css";

/** The reader's two moduli, and the two remainders they ask for. */
const own = kept({ m: 8, n: 12, r: 3, s: 7 });
const GIVEN = [
  { m: 8, n: 12 },
  { m: 4, n: 9 },
  { m: 6, n: 10 },
  { m: 5, n: 5 },
];
const signedBy = (v: number) => (v < 0 ? `− ${-v}` : `+ ${v}`);

/** The reader's own pair of remainders: whether it occurs (`occur`), how one finds a number (`steps`), and one formula for all pairs (`formula`). */
export default function Pair({ show = "occur" }: { show?: "occur" | "steps" | "formula" }) {
  const { m, n, r, s } = own.use();
  const [g, l] = [gcd(m, n), lcm(m, n)];
  const x = meet(m, n, r, s);
  const size = (k: "m" | "n", to: number) => own.set(k === "m" ? { m: to, r: Math.min(r, to - 1) } : { n: to, s: Math.min(s, to - 1) });
  const number = (k: "m" | "n", label: string) => <Scrub value={{ m, n }[k]} min={1} max={12} label={label} on={(v) => size(k, v)} />;
  const rest = (k: "r" | "s", max: number, label: string) => <Scrub value={{ r, s }[k]} min={0} max={max - 1} label={label} on={(v) => own.set({ [k]: v })} />;
  const both = split(m, n, r, s);
  const [, u, v] = euclid(m, n);
  const [a, b] = [u * m, v * n];
  return (
    <>
      <p>
        I ask for a number with the remainder {rest("r", m, "The first remainder")} on division by {number("m", "The first modulus")} and {rest("s", n, "The second remainder")} on division by {number("n", "The second modulus")}.
        {show === "occur" && " Or press a place."}
      </p>
      <Choose
        names={GIVEN.map((o) => `${o.m} and ${o.n}`)}
        at={GIVEN.findIndex((o) => o.m === m && o.n === n)}
        on={(i) => own.set({ ...GIVEN[i], r: Math.min(r, GIVEN[i].m - 1), s: Math.min(s, GIVEN[i].n - 1) })}
        label="Two moduli to begin with"
      />
      {show === "occur" && (
        <div className="places" style={{ gridTemplateColumns: `2em repeat(${n}, minmax(0, 1fr))`, gap: 3 } as React.CSSProperties}>
          <span className="places__name" />
          {upTo(n).map((j) => (
            <span key={j} className="places__name">
              {j}
            </span>
          ))}
          {upTo(m).map((i) => [
            <span key={i} className="places__name">
              {i}
            </span>,
            ...upTo(n).map((j) => {
              const w = meet(m, n, i, j);
              return (
                <button
                  key={`${i},${j}`}
                  type="button"
                  style={{ minHeight: 34 }}
                  aria-label={`Remainders ${i} and ${j}: ${w ?? "no number"}`}
                  data-on={w === null ? "none" : i === r && j === s ? "full" : undefined}
                  data-now={(i === r && j === s) || undefined}
                  onClick={() => own.set({ r: i, s: j })}
                >
                  {w}
                </button>
              );
            }),
          ])}
        </div>
      )}
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        {show === "occur" ? (
          <>
            <p className="big">{x === null ? `No number has the remainders ${r} and ${s}.` : `${x} has the remainders ${r} and ${s}.`}</p>
            <p>
              {x === null
                ? `Every number with the first remainder leaves ${mod(r, g)} on division by ${g}, and every number with the second leaves ${mod(s, g)}.`
                : g === 1
                  ? "The two moduli have no common factor besides 1, and no place is empty."
                  : `Both remainders leave ${mod(r, g)} on division by ${g}, the greatest common divisor of ${m} and ${n}.`}
            </p>
            <p>
              {l} of the {m * n} {m * n === 1 ? "pair occurs" : "pairs occur"}
              {g > 1 ? `, one in ${g}` : ""}. The numbers in the places run from 0 to {l - 1}.
            </p>
          </>
        ) : show === "steps" ? (
          both ? (
            <>
              <p className="big">
                {r} − {s} = {minus(r - s)} = {minus(both.i)} {signedBy(both.j)}
              </p>
              <p>
                {both.i || both.j ? `Here ${minus(both.i)} is a multiple of ${m}, and ${minus(both.j)} is one of ${n}. ` : "There is nothing to split. "}So <i>x</i> = {r} {signedBy(-both.i)} = {minus(r - both.i)}, and from the other side {s} {signedBy(both.j)} = {minus(s + both.j)}.
              </p>
              <p>
                All solutions are {minus(r - both.i)} + {l}
                <i>k</i>, and the smallest one from 0 on is {x}.
              </p>
            </>
          ) : (
            <>
              <p className="big">
                {r} − {s} = {minus(r - s)} cannot be split.
              </p>
              <p>
                A multiple of {m} plus a multiple of {n} is a multiple of {g}, and {minus(r - s)} is none. Change one of the remainders by {Math.min(mod(r - s, g), g - mod(r - s, g))}, and it can.
              </p>
            </>
          )
        ) : g > 1 ? (
          <>
            <p className="big">For your moduli there is no such formula.</p>
            <p>
              {m} and {n} have the common factor {g}, so no multiple of {m} plus a multiple of {n} is 1. Take 4 and 9, and there is one.
            </p>
          </>
        ) : (
          <>
            <p className="big">
              1 = {combine(u, m, v, n)}, so <i>x</i> = {minus(b)} · {r} {a < 0 ? "−" : "+"} {Math.abs(a)} · {s} = {minus(b * r + a * s)}.
            </p>
            <p>
              {minus(b)} leaves {mod(b, m)} and {mod(b, n)}, and {minus(a)} leaves {mod(a, m)} and {mod(a, n)}. Pull at the remainders: the two numbers {minus(b)} and {minus(a)} stay, for all {m * n} pairs.
            </p>
            <p>
              Modulo {l} the result is {x}.
            </p>
          </>
        )}
      </div>
    </>
  );
}
