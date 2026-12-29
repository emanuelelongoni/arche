"use client";

import { Scrub, kept } from "../kit";
import { Chips, Choose, Say, Up, count, raised } from "../ring-shared/parts";
import { common, cycles, degree, derivative, factorsModulo, fixed, gcdOf, inBrackets, text, type Poly } from "./count";
import "./factoring.css";

const own = kept<{ p: number; f: Poly }>({ p: 2, f: [1, 1, 0, 0, 0, 1] });
const GIVEN = [
  { name: "X⁵ + X² + 1", p: 2, f: [1, 0, 1, 0, 0, 1] },
  { name: "X⁵ + X + 1", p: 2, f: [1, 1, 0, 0, 0, 1] },
  { name: "modulo 3", p: 3, f: [0, 2, 0, 0, 0, 1] },
  { name: "a repeated factor", p: 2, f: [1, 0, 1, 0, 1] },
];
const PRIMES = [2, 3, 5];
const turning = kept({ n: 7, p: 2 });

function Equations() {
  const { p, f } = own.use();
  const n = degree(f);
  const twice = common(f, derivative(f), p);
  const repeated = degree(twice) > 0;
  const b = repeated ? [] : fixed(f, p);
  const h = b.find((x) => degree(x) > 0);
  const parts = h ? gcdOf(f, h, p) : [];
  const all = repeated ? [] : factorsModulo(f, p);
  return (
    <Up>
      <p>
        Modulo <Scrub value={PRIMES.indexOf(p)} min={0} max={2} px={30} label="The prime" show={(i) => PRIMES[i]} on={(i) => own.set({ p: PRIMES[i], f: f.map((c, k) => (k === n ? 1 : c % PRIMES[i])) })} />, a polynomial of degree{" "}
        <Scrub value={n} min={2} max={8} px={24} label="The degree" on={(to) => own.set({ f: Array.from({ length: to + 1 }, (_, i) => (i === to ? 1 : i < n ? f[i] : 0)) })} />. Touch its coefficients, from the constant term on.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.p === p && g.f.join() === f.join())} on={(i) => own.set({ p: GIVEN[i].p, f: GIVEN[i].f })} label="A polynomial to begin with" />
      <Chips of={f.slice(0, n)} label="The coefficients, from the constant term on" on={(c, i) => own.set({ f: f.map((x, k) => (k === i ? (c + 1) % p : x)) })} shade={(c) => (c ? "yes" : undefined)} />
      <Say high="10em">
        <p className="big">
          {text(f)}: {repeated ? "a factor is repeated." : `${count(b.length, "factor")}.`}
        </p>
        {repeated ? (
          <p>The derivative {text(derivative(f).map((c) => c % p))} and the polynomial have the common divisor {text(twice)}. So the theorem does not speak of this one.</p>
        ) : (
          <>
            <p>
              The {n} equations for a{raised(p)} = a leave {b.length === 1 ? "one number" : `${b.length} numbers`} free. {h ? `So there is a solution that is not a constant, h = ${text(h, "x")}.` : "So only the constants are solutions, and the polynomial is irreducible."}
            </p>
            {h && (
              <p>
                The greatest common divisors with h − c, for {p === 2 ? "c = 0 and 1" : `c = 0 to ${p - 1}`}, give {parts.map((g) => inBrackets(g)).join(" · ")}.{" "}
                {parts.length === b.length ? "These are all the factors." : `Not all of these are irreducible. Other solutions split them further, and in the end one gets ${all.map((g) => inBrackets(g)).join(" · ")}.`}
              </p>
            )}
          </>
        )}
      </Say>
    </Up>
  );
}

function Cycles() {
  const { n, p } = turning.use();
  const ok = n % p !== 0;
  let free = n;
  while (free % p === 0) free /= p;
  const all = ok ? cycles(n, p) : [];
  const sizes = all.map((c) => c.length).sort((a, b) => a - b);
  return (
    <Up>
      <p>
        <i>X</i>ⁿ − 1 with <i>n</i> = <Scrub value={n} min={1} max={40} px={12} label="The exponent n" on={(v) => turning.set({ n: v })} />, modulo <Scrub value={PRIMES.indexOf(p)} min={0} max={2} px={30} label="The prime" show={(i) => PRIMES[i]} on={(i) => turning.set({ p: PRIMES[i] })} />.
      </p>
      <Choose names={["n = 7", "n = 9", "n = 15", "n = 12"]} at={[7, 9, 15, 12].indexOf(n)} on={(i) => turning.set({ n: [7, 9, 15, 12][i] })} label="An exponent to begin with" />
      {ok && (
        <div className="cyclelist">
          {all.map((c) => (
            <span key={c[0]}>{c.join(" → ")}</span>
          ))}
        </div>
      )}
      <Say high="6em">
        <p className="big">{ok ? `${count(all.length, "cycle")}, so ${count(all.length, "factor")}.` : `${p} divides ${n}. Here one cannot count by cycles.`}</p>
        <p>
          {ok
            ? `${all.length === 1 ? "Its degree is" : "The degrees are"} ${sizes.join(" + ")}${all.length > 1 ? ` = ${n}` : ""}. Multiplying by ${p} ${n > 1 ? "moves the numbers round" : "has only 0 to move"}, and one has not looked at a single factor.`
            : `Multiplying by ${p} does not permute the remainders, so they do not all lie on cycles. And X${n > 1 ? raised(n) : ""} − 1 = (X${n / p > 1 ? raised(n / p) : ""} − 1)${raised(p)}, so factors are repeated. The different ones are those of X${free > 1 ? raised(free) : ""} − 1.`}
        </p>
      </Say>
    </Up>
  );
}

/** Linear equations count the factors of a polynomial modulo a prime (`equations`); for Xⁿ − 1 one follows the exponents (`cycles`). */
export default function OwnCount({ show = "equations" }: { show?: "equations" | "cycles" }) {
  return show === "equations" ? <Equations /> : <Cycles />;
}
