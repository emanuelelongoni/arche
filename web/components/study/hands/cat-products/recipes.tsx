"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { then, type Table } from "./tables";
import "./tables.css";

const [GOODS, CAKES, PARTIES] = [["eggs", "cups of flour"], ["cake", "loaf"], ["birthday", "picnic"]];
const MANY = ["cakes", "loaves"];

/** The two tables of the opening with the reader's own numbers, and the third one that does the work of both. */
export default function Recipes() {
  const [{ b, a }, set] = useState<{ b: Table; a: Table }>({ b: [[3, 1], [2, 4]], a: [[2, 1], [1, 3]] });
  const [[i, j], look] = useState([0, 0]);
  const change = (t: Table, r: number, c: number, v: number) => t.map((row, k) => row.map((o, l) => (k === r && l === c ? v : o)));
  const c = then(b, a);
  const table = (name: string, t: Table, rows: string[], cols: string[], way: (r: number, k: number) => number | undefined, put: (t: Table) => void) => (
    <table>
      <caption>{name}</caption>
      <thead>
        <tr>
          <th />
          {cols.map((x) => (
            <th key={x}>{x}</th>
          ))}
        </tr>
      </thead>
      <tbody>
        {rows.map((x, r) => (
          <tr key={x}>
            <th>{x}</th>
            {cols.map((y, k) => (
              <td key={y} data-way={way(r, k)}>
                <Scrub value={t[r][k]} min={0} max={9} label={`${x} for a ${y}`} on={(v) => put(change(t, r, k, v))} />
              </td>
            ))}
          </tr>
        ))}
      </tbody>
    </table>
  );
  const one = (k: number) => `${b[i][k]} · ${a[k][j]}`;
  return (
    <>
      <p>Pull the numbers of the two small tables, and press an entry of the third.</p>
      <div className="duo">
        <div className="recipes">
          {table("then: for one of these", b, GOODS, CAKES, (r, k) => (r === i ? k : undefined), (t) => set({ b: t, a }))}
          {table("first: for one of these", a, MANY, PARTIES, (r, k) => (k === j ? r : undefined), (t) => set({ b, a: t }))}
          <table className="sum">
            <caption>both at once</caption>
            <thead>
              <tr>
                <th />
                {PARTIES.map((x) => (
                  <th key={x}>{x}</th>
                ))}
              </tr>
            </thead>
            <tbody>
              {GOODS.map((x, r) => (
                <tr key={x}>
                  <th>{x}</th>
                  {PARTIES.map((y, k) => (
                    <td key={y}>
                      <button type="button" aria-pressed={r === i && k === j} aria-label={`${x} for a ${y}: ${c[r][k]}`} onClick={() => look([r, k])}>
                        {c[r][k]}
                      </button>
                    </td>
                  ))}
                </tr>
              ))}
            </tbody>
          </table>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            {one(0)} + {one(1)} = {c[i][j]}
          </p>
          <p>
            A {PARTIES[j]} takes {c[i][j]} {GOODS[i]}: {b[i][0] * a[0][j]} by way of the cakes, {b[i][1] * a[1][j]} by way of the loaves.
          </p>
          <p>
            Entry by entry one would get {b[i][j]} · {a[i][j]} = {b[i][j] * a[i][j]}.{" "}
            {i === j ? `This counts the ${GOODS[i]} in the ${MANY[i]} and forgets the ${MANY[1 - i]}.` : `This multiplies the ${GOODS[i]} for a ${CAKES[j]} by the number of ${MANY[i]}, and answers nobody's question.`}
          </p>
        </div>
      </div>
    </>
  );
}
