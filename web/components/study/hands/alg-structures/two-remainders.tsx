"use client";

import { useState } from "react";
import { listed } from "../alg-shared/press";
import { Choose, Scrub, kept } from "../kit";
import { gcd, lcm, places } from "./heaps";
import "../alg-shared/small.css";

const BY = [2, 3, 4, 6];
const own = kept({ i: 2, j: 3 });
const CHAIN = [
  [[0], [1]],
  [[], [2]],
];

function Pull() {
  const { i, j } = own.use();
  return (
    <>
      <Scrub value={i} min={0} max={3} px={26} label="Rows by the remainder by" show={(v) => BY[v]} on={(v) => own.set({ i: v })} />, and its column the remainder by <Scrub value={j} min={0} max={3} px={26} label="Columns by the remainder by" show={(v) => BY[v]} on={(v) => own.set({ j: v })} />
    </>
  );
}

/** The table of two remainders of an hour, with a place that the reader presses (`table`), or with two hours as opposite corners of a rectangle (`corner`). */
export default function TwoRemainders({ show = "table" }: { show?: "table" | "corner" }) {
  const { i, j } = own.use();
  const [m, n] = [BY[i], BY[j]];
  const [at, put] = useState<[number, number]>([1, 1]);
  const [chain, setChain] = useState(0);
  const [two, pick] = useState<[number, number]>([0, 7]);
  const corner = show === "corner";
  const table = corner && chain ? CHAIN : places(m, n);
  const where = (h: number) => [table.findIndex((r) => r.some((c) => c.includes(h))), table.find((r) => r.some((c) => c.includes(h)))!.findIndex((c) => c.includes(h))];
  const [r, s] = [Math.min(at[0], m - 1), Math.min(at[1], n - 1)];
  const [a, c] = chain && corner ? ([0, 2] as const) : two;
  const [[ra, ca], [rc, cc]] = [where(a), where(c)];
  const flat = ra === rc || ca === cc;
  const one = table[ra][cc];
  const here = table[Math.min(r, table.length - 1)][Math.min(s, table[0].length - 1)];
  const [full, taken] = [12 / lcm(m, n), lcm(m, n)];
  const cell = (x: number, y: number) => {
    if (!corner) return { "data-lit": (x === r && y === s) || undefined };
    if ((x === ra && y === ca) || (x === rc && y === cc)) return { "data-lit": true };
    return { "data-other": (!flat && ((x === ra && y === cc) || (x === rc && y === ca))) || undefined };
  };
  return (
    <>
      {corner && <Choose names={["the clock", "the chain 0 < 1 < 2"]} at={chain} on={setChain} label="Whose table" />}
      {corner && chain ? (
        <p>The rows are {"{0, 1}"} and {"{2}"}, the columns {"{0}"} and {"{1, 2}"}. The dark corners are 0 and 2.</p>
      ) : (
        <p>
          The row of an hour is its remainder by <Pull />. {corner ? "Press two hours, one after the other. They are two corners of a rectangle. Who stands in the other two?" : "Press a place."}
        </p>
      )}
      <div className="duo duo--even">
        <div style={{ overflowX: "auto" }}>
          <table className="cellgrid">
            <tbody>
              {table.map((row, x) => (
                <tr key={x}>
                  <th scope="row">{corner && chain ? "" : x}</th>
                  {row.map((hours, y) => (
                    <td key={y}>
                      {corner && (chain || !hours.length) ? (
                        <span className={`cell${hours.length ? "" : " cell--empty"}`} {...cell(x, y)}>
                          {hours.join(", ")}
                        </span>
                      ) : (
                        <button type="button" className={hours.length ? "" : "cell--empty"} aria-label={`Row ${x}, column ${y}: ${hours.join(", ") || "empty"}`} {...cell(x, y)} onClick={() => (corner ? pick([two[1], hours[0]]) : put([x, y]))}>
                          {hours.join(", ")}
                        </button>
                      )}
                    </td>
                  ))}
                </tr>
              ))}
              {!(corner && chain) && (
                <tr>
                  <th />
                  {table[0].map((_, y) => (
                    <th key={y}>{y}</th>
                  ))}
                </tr>
              )}
            </tbody>
          </table>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          {!corner ? (
            <>
              <p className="big">{here.length ? `“${r}” and “${s}”: ${here.length === 1 ? `your hour is ${here[0]}` : `it is ${listed(here).replace(" and ", " or ")}`}.` : `“${r}” and “${s}”: you have made a mistake.`}</p>
              <p>
                There are {m * n} places. {taken === m * n ? "None is empty" : `${m * n - taken} of them are empty`}, and {full === 1 ? "none holds more than one hour" : `each taken place holds ${full} hours`}.
              </p>
              <p>{taken === m * n && full === 1 ? "So the table is the clock." : full === 1 ? "So the two remainders always tell the hour, but not every pair of remainders is possible." : taken === m * n ? "So every pair of remainders is possible, but it does not tell the hour." : "So both things go wrong at once."}</p>
            </>
          ) : chain ? (
            <>
              <p className="big">One is taken, the other is empty.</p>
              <p>1 stands in the row of 0 and the column of 2. Nothing stands in the row of 2 and the column of 0. The keys “smaller” and “larger” offer no way there.</p>
            </>
          ) : flat ? (
            <>
              <p className="big">No rectangle.</p>
              <p>{a === c ? "You have pressed the same place twice." : `${a} and ${c} are already in one ${ra === rc ? "row" : "column"}.`} Press an hour in another row and another column.</p>
            </>
          ) : one.length ? (
            <>
              <p className="big">Both are taken.</p>
              <p>
                In the row of {a} and the column of {c} stands b = {one[0]}. In the row of {c} and the column of {a} stands {a} − {one[0]} + {c}, on the clock {(a - one[0] + c + 12) % 12}.
              </p>
              <p>From three corners a, b, c one gets the fourth, a − b + c.</p>
            </>
          ) : (
            <>
              <p className="big">Both are empty.</p>
              <p>
                {a} and {c} have different remainders by {gcd(m, n)}, and this is known from the row alone and from the column alone. On a clock you will never find one of the two corners taken and the other empty.
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
