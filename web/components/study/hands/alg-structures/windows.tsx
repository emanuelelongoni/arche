"use client";

import { Choose, Scrub, kept } from "../kit";
import { sides, windows } from "./yes-no";
import "../alg-shared/small.css";

const GIVEN = [
  { name: "12, 18, 40", t: [12, 18, 40] },
  { name: "4, 6, 9", t: [4, 6, 9] },
  { name: "7, 11, 13", t: [7, 11, 13] },
  { name: "30, 30, 8", t: [30, 30, 8] },
];
const own = kept({ t: [20, 30, 24] });
const LETTER = ["a", "b", "c"];

/** The reader's three numbers: both sides of the equation (`values`), and the same through the windows "does it divide?" (`windows`). */
export default function Windows({ show = "values" }: { show?: "values" | "windows" }) {
  const { t } = own.use();
  const { low, high, left, right } = sides(t);
  const all = windows(t);
  const on = all.filter((w) => w.seen.filter(Boolean).length > 1);
  const n = (i: number) => <Scrub key={i} value={t[i]} min={1} max={60} px={8} label={`The number ${LETTER[i]}`} on={(v) => own.set({ t: t.map((x, j) => (j === i ? v : x)) })} />;
  return (
    <>
      <p>
        {show === "values" ? "Try it with three numbers of your own:" : "Your three numbers again:"} a = {n(0)}, b = {n(1)}, c = {n(2)}.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.t.join() === t.join())} on={(i) => own.set({ t: GIVEN[i].t })} label="Three numbers to begin with" />
      {show === "values" ? (
        <div aria-live="polite">
          <p>
            Greatest common divisors: {low.join(", ")}. The least common multiple of these is <b>{left}</b>.
          </p>
          <p>
            Least common multiples: {high.join(", ")}. The greatest common divisor of these is <b>{right}</b>.
          </p>
        </div>
      ) : (
        <div className="duo duo--even">
          <table className="cellgrid" style={{ minHeight: 0 }}>
            <thead>
              <tr>
                <th>divisible by</th>
                {LETTER.map((l) => (
                  <th key={l}>{l}</th>
                ))}
                <th>left</th>
                <th>right</th>
              </tr>
            </thead>
            <tbody>
              {all.map(({ q, seen }) => {
                const [x, y, z] = seen;
                const cells = [x, y, z, (x && y) || (y && z) || (z && x), (x || y) && (y || z) && (z || x)];
                return (
                  <tr key={q}>
                    <th scope="row">{q}</th>
                    {cells.map((c, i) => (
                      <td key={i}>
                        <span className="cell" style={{ minHeight: 28, minWidth: 34 }} data-lit={c || undefined}>
                          {c ? 1 : 0}
                        </span>
                      </td>
                    ))}
                  </tr>
                );
              })}
            </tbody>
          </table>
          <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
            <p className="big">{all.length ? "The last two columns agree." : "There is nothing to see."}</p>
            <p>{all.length ? "In each window your numbers are zeros and ones, so each line is one of the eight cases. Both sides are 1 if at least two of the three are." : "All three numbers are 1, and every window shows zeros."}</p>
            {all.length > 0 && <p>{on.length ? `The windows with 1 at the end give the result back: ${on.map((w) => w.p).join(" · ")}${on.length > 1 ? ` = ${left}` : ""}.` : "No window has a 1 at the end. So the result is divisible by no prime number, and it is 1."}</p>}
          </div>
        </div>
      )}
    </>
  );
}
