"use client";

import { Choose, Scrub, kept } from "../kit";
import { Chips, Say, and, count } from "../ring-shared/parts";
import { columns, gcd, hours, inverse, zeroDivisors } from "./residues";
import "./own-columns.css";

/** The reader's own clock, with n hours, and the hour a by which one multiplies. */
const own = kept({ n: 12, a: 8 });
const GIVEN = [
  { n: 12, a: 8 },
  { n: 25, a: 10 },
  { n: 13, a: 5 },
  { n: 12, a: 5 },
];

function Columns({ n, a }: { n: number; a: number }) {
  const all = columns(n, a);
  const g = all[0].from.length;
  const z = zeroDivisors(n).length;
  const bound = (z + 1) ** 2;
  return (
    <>
      <div className="cols" role="img" aria-label={all.map((c) => `${and(c.from)} to ${c.value}`).join("; ")}>
        {all.map((c) => (
          <div key={c.value} data-zero={c.value ? undefined : ""}>
            {c.from.map((y) => (
              <span key={y}>{y}</span>
            ))}
            <b>{c.value}</b>
          </div>
        ))}
      </div>
      <Say high="8.5em">
        <p className="big">
          {count(all.length, "column")} with {count(g, "number")} in each: {all.length} · {g} = {n}.
        </p>
        <p>
          {a === 0
            ? "Times 0 sends everything to 0. We do not count 0 as a zero divisor, so nothing follows from this."
            : g === 1
              ? `Only 0 is sent to 0. So ${a} is no zero divisor, and this column by column says nothing about the size.`
              : `The first column holds what kills ${a}: ${g - 1 === 1 ? "one zero divisor" : `${g - 1} zero divisors`}, and 0. Below the line stand the multiples of ${a}: ${all.length - 1 === 1 ? "one zero divisor" : `${all.length - 1} zero divisors`}, and 0.`}
        </p>
        <p>
          {z
            ? `In all, this clock has ${count(z, "zero divisor")}. So it can have at most (${z} + 1)² = ${bound} hours. ${bound === n ? "It has as many as that." : `It has ${n}.`}`
            : "This clock has no zero divisor at all. Then the theorem gives no bound."}
        </p>
      </Say>
    </>
  );
}

function Kinds({ n, a }: { n: number; a: number }) {
  const z = zeroDivisors(n).length;
  const d = gcd(a, n);
  return (
    <>
      <Chips of={hours(n)} label="The hours. Choose one" at={a} on={(x) => own.set({ a: x })} shade={(x) => (gcd(x, n) === 1 ? "yes" : x ? "warm" : "off")} />
      <Say high="7.5em">
        <p className="big">{n === 1 ? "On this clock 0 = 1." : a === 0 ? "0 is of neither kind." : d > 1 ? `${a} is a zero divisor: ${a} · ${n / d} = ${(a * n) / d} is 0.` : `${a} is a unit: ${a} · ${inverse(n, a)} = ${a * inverse(n, a)!} is 1.`}</p>
        <p>
          {n > 1 && a > 0 && `The greatest common divisor of ${a} and ${n} is ${d}. `}
          {n === 1 ? "Its only hour is a unit, but this is not a field, because there 1 is not 0." : `Green are the ${count(n - 1 - z, "unit")}${z ? `, and orange the ${count(z, "zero divisor")}. With 0 these are all ${n} hours.` : `. There is nothing else but 0, so this clock is a field, and ${n} is a prime.`}`}
        </p>
      </Say>
    </>
  );
}

/** One clock in two parts of the text: the columns of y ↦ ya (`columns`), and what kind of element each hour is (`kinds`). */
export default function OwnColumns({ show = "columns" }: { show?: "columns" | "kinds" }) {
  const { n, a } = own.use();
  const Part = show === "columns" ? Columns : Kinds;
  return (
    <>
      <p>
        {show === "columns" ? "A clock" : "Your clock"} with <Scrub value={n} min={1} max={27} label="Hours of the clock" on={(to) => own.set({ n: to, a: Math.min(a, to - 1) })} /> {n === 1 ? "hour" : "hours"}
        {show === "columns" ? (
          <>
            , and every hour multiplied by <Scrub value={a} min={0} max={n - 1} label="The factor" on={(to) => own.set({ a: to })} />.
          </>
        ) : (
          ". Touch an hour."
        )}
      </p>
      <Choose names={GIVEN.map((g) => (show === "columns" ? `${g.n} hours, times ${g.a}` : `${g.a} among ${g.n}`))} at={GIVEN.findIndex((g) => g.n === n && g.a === a)} on={(i) => own.set(GIVEN[i])} label="A clock to begin with" />
      <Part n={n} a={a} />
    </>
  );
}
