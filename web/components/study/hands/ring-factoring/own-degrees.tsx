"use client";

import { kept } from "../kit";
import { Choose, Say, Up, and } from "../ring-shared/parts";
import { Coefficients } from "./coefficients";
import { degree, divide, factor, factorsModulo, inBrackets, isPrime, sums, text, type Poly } from "./polynomials";
import "./factoring.css";

const own = kept<{ f: Poly }>({ f: [2, 1, 0, 1, 1] });
const FIRST = [
  { name: "from the text", f: [2, 1, 0, 1, 1] },
  { name: "X⁴ + 8X + 12", f: [12, 8, 0, 0, 1] },
  { name: "a product", f: [2, 0, 3, 0, 1] },
];
const MORE = [...FIRST, { name: "X⁴ + 1", f: [1, 0, 0, 0, 1] }];
const FEW = [2, 3, 5, 7, 11];
const MANY = Array.from({ length: 40 }, (_, i) => i).filter(isPrime);
const D = [0, 1, 2, 3, 4];

/** The same factors as powers. */
const product = (all: Poly[]) => {
  const said = all.map((g) => (degree(g) === 1 && !g[0] && all.length > 1 ? "X" : inBrackets(g)));
  return [...new Set(said)].map((t) => ({ t, n: said.filter((s) => s === t).length })).map(({ t, n }) => t + (n > 1 ? "⁰¹²³⁴"[n] : "")).join(" ");
};

/** A polynomial of degree 4 and what each prime allows for the degree of a factor; with `many`, more primes. */
export default function OwnDegrees({ show = "few" }: { show?: "few" | "many" }) {
  const { f } = own.use();
  const many = show === "many";
  const given = many ? MORE : FIRST;
  const rows = (many ? MANY : FEW).map((p) => {
    const g = factorsModulo(f, p);
    return { p, g, s: sums(g.map(degree)) };
  });
  const left = D.filter((d) => rows.every((r) => r.s.includes(d)));
  const proved = left.length === 2;
  const g = proved ? null : factor(f);
  const between = left.filter((d) => d > 0 && d < 4);
  return (
    <Up>
      <p>
        {many ? "Your polynomial again" : "Your own polynomial"}: <Coefficients f={f} min={-12} max={16} on={(to) => own.set({ f: to })} />
      </p>
      <Choose names={given.map((x) => x.name)} at={given.findIndex((x) => x.f.join() === f.join())} on={(i) => own.set({ f: given[i].f })} label="A polynomial to begin with" />
      <table className="degrees">
        <thead>
          <tr>
            <th scope="col">modulo</th>
            <th scope="col" data-said>
              {many ? "degrees of the factors" : "irreducible factors"}
            </th>
            {D.map((d) => (
              <th key={d} scope="col">
                {d}
              </th>
            ))}
          </tr>
        </thead>
        <tbody>
          {rows.map((r) => (
            <tr key={r.p}>
              <th scope="row">{r.p}</th>
              <td data-said>{many ? r.g.map(degree).join(", ") : product(r.g)}</td>
              {D.map((d) => (
                <td key={d} data-on={r.s.includes(d) ? "yes" : "no"} aria-label={r.s.includes(d) ? "possible" : "not possible"} />
              ))}
            </tr>
          ))}
        </tbody>
        <tfoot>
          <tr>
            <th scope="row">all</th>
            <td data-said>possible for every prime above</td>
            {D.map((d) => (
              <td key={d} data-on={left.includes(d) ? (d && d < 4 ? "warm" : "yes") : "no"} aria-label={left.includes(d) ? "possible" : "not possible"} />
            ))}
          </tr>
        </tfoot>
      </table>
      <Say high="7em">
        {proved ? (
          <>
            <p className="big">Only 0 and 4 are left. It is irreducible over the rational numbers.</p>
            <p>{rows.some((r) => r.s.length === 2) ? `Modulo ${rows.find((r) => r.s.length === 2)!.p} it is irreducible already. This prime alone would be enough.` : "None of these primes proves it alone."}</p>
          </>
        ) : (
          <>
            <p className="big">
              These primes leave room for the {between.length === 1 ? "degree" : "degrees"} {and(between)}.
            </p>
            <p>
              {g
                ? `And there is a rational factor: ${text(f)} = ${inBrackets(g)} · ${inBrackets(divide(f, g)!)}.`
                : `But there is no rational factor. ${many && f.join() === "1,0,0,0,1" ? "For X⁴ + 1 no prime will ever show it." : "Another prime may show it, or none."}`}
            </p>
          </>
        )}
      </Say>
    </Up>
  );
}
