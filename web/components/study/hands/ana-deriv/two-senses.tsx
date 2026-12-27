"use client";

import { Fragment, useState } from "react";
import { Scrub } from "../kit";
import { core, excess, factors, remainder, sides, type Side } from "./senses";
import "./deriv.css";

const real = ([a, b]: Side) => {
  const v = Number(excess([a, b])) / Number(b * b);
  if (Math.abs(v) >= 0.001) return v.toFixed(3).replace("-", "−");
  const t = v.toFixed(20);
  const first = t.search(/[1-9]/);
  return t.slice(0, first + 1) + "…";
};
const Power = ({ p, e }: { p: number; e: number }) => (e === 1 ? <>{p}</> : <>{p}<sup>{e}</sup></>);

/** The reader chooses the first side of the square, and sees in which senses the walk solves x² = 2. */
export default function TwoSenses() {
  const [s, set] = useState(4);
  const walk = sides(s);
  const own = factors(s * s - 2);
  const primes = factors(core(s));
  const lost = s % 2 === 0;
  const names = primes.map(([p]) => p).join(" and ");
  return (
    <>
      <p>
        Begin with another whole number: <Scrub value={s} min={1} max={12} px={20} label="The first side" on={set} />
      </p>
      <div className="senses-scroll">
        <table className="steps-table">
          <thead>
            <tr>
              <th>side</th>
              <th>area minus 2</th>
              <th>its numerator</th>
            </tr>
          </thead>
          <tbody>
            {walk.map((x, k) => {
              const fs = k ? primes.map(([p, e]) => [p, e * 2 ** k]) : own;
              return (
                <tr key={k}>
                  <td>{x[1] === 1n ? String(x[0]) : <>{String(x[0])}/{String(x[1])}</>}</td>
                  <td>{real(x)}</td>
                  <td>
                    {excess(x) < 0n && "−"}
                    {fs.length ? fs.map(([p, e], j) => <Fragment key={p}>{j > 0 && " · "}<Power p={p} e={e} /></Fragment>) : "1"}
                  </td>
                </tr>
              );
            })}
          </tbody>
        </table>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
        <p className="big">{primes.length ? `It goes to √2, and in the sense of ${names} it solves x² = 2 as well.` : "It goes to √2, and in no other sense does it come nearer to a solution."}</p>
        {lost && <p>The factor 2 of the first numerator is cancelled in the first step, and it never comes back.</p>}
        {primes.map(([p, e]) => {
          const rows = [0, 1, 2].map((k) => {
            const m = BigInt(p) ** BigInt(e * 2 ** k);
            return { k, m, e: e * 2 ** k, r: remainder(walk[k], m) };
          });
          return (
            <p key={p}>
              With remainders:{" "}
              {rows.map(({ k, r, e: n }) => (
                <Fragment key={k}>
                  {k > 0 && (k === 2 ? ", and " : ", ")}
                  the square of {String(r)} is 2 modulo <Power p={p} e={n} />
                </Fragment>
              ))}
              .
            </p>
          );
        })}
        {!primes.length && <p>The numerator stays 1, and 1 is divisible by no prime. Try other starts.</p>}
      </div>
    </>
  );
}
