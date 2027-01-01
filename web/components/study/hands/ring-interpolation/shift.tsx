"use client";

import { Choose, Scrub, kept } from "../kit";
import { Mixed3 } from "./mixed";
import { minus, mod } from "../ring-quotient/integers";
import { parts, type Vec3 } from "./curve";
import "../ring-quotient/cells.css";

/** The reader's own vector, whole numbers, and the prime of the second part. */
const own = kept<{ v: Vec3; p: number }>({ v: [1, 2, 6], p: 3 });
const PRIMES = [2, 3, 5, 7];
const NAMES = ["first", "second", "third"];

/** The reader's vector under (a, b, c) -> (c, a, b): its two parts over the real numbers (`mean`), and over the remainders by a prime (`mod`). */
export default function Shift({ show = "mean" }: { show?: "mean" | "mod" }) {
  const { v, p } = own.use();
  const small = show === "mod";
  const w = (small ? v.map((a) => mod(a, p)) : v) as Vec3;
  const entries = v.map((a, k) => <Scrub key={k} value={small ? w[k] : a} min={small ? 0 : -9} max={small ? p - 1 : 9} label={`The ${NAMES[k]} entry`} on={(n) => own.set({ v: v.map((o, j) => (j === k ? n : o)) as Vec3 })} />);
  const sum = w[0] + w[1] + w[2];
  const cut = small ? parts(w, p) : null;
  const row = (name: string, cells: React.ReactNode[], on?: string) => [
    <span key={name} className="places__name">
      {name}
    </span>,
    ...cells.map((c, k) => (
      <span key={`${name}${k}`} data-on={on}>
        {c}
      </span>
    )),
  ];
  const third = (n: number) => <Mixed3 n={n} />;
  const grid = { gridTemplateColumns: "6.5em repeat(3, minmax(0, 1fr))" } as React.CSSProperties;
  const twice = small && !cut && sum % p === 0;
  return (
    <>
      <p>
        {small ? (
          <>
            This is still your vector, but its entries are now remainders by <Scrub value={PRIMES.indexOf(p)} min={0} max={3} px={30} label="The prime" show={(i) => PRIMES[i]} on={(i) => own.set({ p: PRIMES[i] })} />.
          </>
        ) : (
          "Pull at the entries. The vector is taken apart at once."
        )}
      </p>
      {small && <Choose names={PRIMES.map((q) => `ℤ/${q}`)} at={PRIMES.indexOf(p)} on={(i) => own.set({ p: PRIMES[i] })} label="The field" />}
      <div className="places" style={grid}>
        {row("your v", entries)}
        {small ? (cut ? [row("in the line", [cut.mean, cut.mean, cut.mean], "full"), row("in the plane", cut.rest, "part")] : [row("in the line", ["?", "?", "?"], "none"), row("in the plane", ["?", "?", "?"], "none")]) : [row("in the line", [third(sum), third(sum), third(sum)], "full"), row("in the plane", v.map((a) => third(3 * a - sum)), "part")]}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        {!small ? (
          <>
            <p className="big">{!sum ? "The mean is 0. Your vector lies in the plane already." : w[0] === w[1] && w[1] === w[2] ? "Your vector lies in the line already, and nothing is left for the plane." : <>The mean of your entries is {third(sum)}.</>}</p>
            <p>
              Move the entries on by one place: ({minus(v[2])}, {minus(v[0])}, {minus(v[1])}). The part in the line is still the same. In the plane the three entries add up to 0, before and after.
            </p>
          </>
        ) : cut ? (
          <>
            <p className="big">
              Modulo {p} it works: one third is {[0, 1, 2, 3, 4, 5, 6].find((k) => (3 * k) % p === 1)}.
            </p>
            <p>
              For 3 · {[0, 1, 2, 3, 4, 5, 6].find((k) => (3 * k) % p === 1)} is 1 modulo {p}. The sum of your entries is {mod(sum, p)}, and a third of it is {cut.mean}. The entries of the second part add up to 0 modulo {p}.
            </p>
          </>
        ) : (
          <>
            <p className="big">{twice ? "Here your vector lies in the plane, and it can be taken apart in three ways." : "Here your vector cannot be taken apart."}</p>
            <p>
              {twice
                ? `The line lies in the plane too. So one may take away (0, 0, 0), (1, 1, 1) or (2, 2, 2), and what is left is in the plane each time.`
                : `The entries of (1, 1, 1) add up to 3 = 0. So everything in the line and everything in the plane has the sum 0, and yours has the sum ${mod(sum, p)}.`}
            </p>
          </>
        )}
      </div>
    </>
  );
}
