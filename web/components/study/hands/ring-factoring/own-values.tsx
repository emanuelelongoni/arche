"use client";

import { kept, signed } from "../kit";
import { Chips, Choose, Say, Up, count } from "../ring-shared/parts";
import { Coefficients } from "./coefficients";
import { at, divide, factor, inBrackets, isPrime, text, type Poly } from "./polynomials";
import "./factoring.css";

const own = kept<{ f: Poly }>({ f: [17, 1, 1] });
const GIVEN = [
  { name: "X² + X + 17", f: [17, 1, 1] },
  { name: "four, and a product", f: [5, -6, 1] },
  { name: "X² + X + 4", f: [4, 1, 1] },
];
const PLACES = Array.from({ length: 17 }, (_, i) => i - 6);

/** At how many places has a polynomial of degree 2 a prime value? More than four are a proof. */
export default function OwnValues() {
  const { f } = own.use();
  const good = (m: number) => isPrime(Math.abs(at(f, m)));
  const n = PLACES.filter(good).length;
  const g = factor(f);
  return (
    <Up>
      <p>
        Your own polynomial of degree 2: <Coefficients f={f} min={-20} max={41} px={9} on={(to) => own.set({ f: to })} />. Below stand its values at {signed(PLACES[0])}, {signed(PLACES[1])}, … up to {PLACES.at(-1)}.
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.f.join() === f.join())} on={(i) => own.set({ f: GIVEN[i].f })} label="A polynomial to begin with" />
      <Chips of={PLACES} label="The values. Those that are prime up to the sign are marked" say={(m) => signed(at(f, m))} shade={(m) => (good(m) ? "yes" : "off")} />
      <Say high="7em">
        <p className="big">
          {count(n, "prime value")}. {n > 4 ? "This proves that it is irreducible." : "This proves nothing."}
        </p>
        <p>
          {PLACES.some((m) => good(m) && at(f, m) < 0) && "A minus sign does not count. "}
          {n > 4
            ? "At more than 2 · 2 places one of two factors would be 1 or −1, and this is too often."
            : g
              ? `And it is a product: ${text(f)} = ${inBrackets(g)} · ${inBrackets(divide(f, g)!)}. Each factor can be 1 or −1 at two places.`
              : "It is irreducible all the same. Perhaps there are more prime values farther away, and perhaps there are none."}
        </p>
      </Say>
    </Up>
  );
}
