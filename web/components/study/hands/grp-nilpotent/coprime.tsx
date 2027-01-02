"use client";

import { useMemo, useState } from "react";
import { Choose } from "../kit";
import { cyclic, order, permutations, polygon, product } from "./groups";
import "./nilpotent.css";

const CASES = [
  { name: "C₃ × D₄", make: () => product(cyclic(3), polygon(4)) },
  { name: "S₃", make: () => polygon(3) },
  { name: "Hexagon", make: () => polygon(6) },
  { name: "C₃ × S₃", make: () => product(cyclic(3), polygon(3)) },
  { name: "A₄", make: () => permutations([[1, 2, 0, 3], [1, 0, 3, 2]]) },
];
const only = (n: number, p: number) => {
  while (n % p === 0) n /= p;
  return n === 1;
};

/** The orders of xy, where the order of x is a power of 3 and that of y a power of 2. */
export default function Coprime() {
  const [c, choose] = useState(0);
  const { xs, ys, of } = useMemo(() => {
    const g = CASES[c].make();
    const all = g.names.map((name, i) => ({ i, name, n: order(g, i) }));
    const by = (p: number) => all.filter((x) => only(x.n, p)).sort((x, y) => x.n - y.n);
    return { xs: by(3), ys: by(2), of: (x: number, y: number) => all[g.mul[x][y]].n };
  }, [c]);
  const wrong = xs.reduce((s, x) => s + ys.filter((y) => of(x.i, y.i) !== x.n * y.n).length, 0);
  return (
    <>
      <Choose names={CASES.map((v) => v.name)} at={c} on={choose} label="Which group" />
      <p>
        Rows: elements whose order is a power of 3. Columns: elements whose order is a power of 2. In the table: the order of the product.
      </p>
      <div className="nil__scroll">
        <table className="nil__orders">
          <thead>
            <tr>
              <td />
              {ys.map((y) => (
                <th key={y.i} scope="col">
                  {y.name}
                  <small>{y.n}</small>
                </th>
              ))}
            </tr>
          </thead>
          <tbody>
            {xs.map((x) => (
              <tr key={x.i}>
                <th scope="row">
                  {x.name}
                  <small>{x.n}</small>
                </th>
                {ys.map((y) => {
                  const n = of(x.i, y.i);
                  return (
                    <td key={y.i} data-off={n !== x.n * y.n || undefined}>
                      {n}
                    </td>
                  );
                })}
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      <p aria-live="polite">{wrong ? `In ${wrong} coloured places the orders do not multiply.` : "Everywhere the orders multiply."}</p>
    </>
  );
}
