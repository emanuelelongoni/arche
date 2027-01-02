"use client";

import { useState } from "react";
import { Choose, Scrub, kept, signed } from "../kit";
import { sign, ways } from "./pairings";
import "./own-table.css";

const T = (rows: string[]) => rows.map((r) => [...r].map((c) => c === "1"));
const GIVEN = [
  { name: "Ada, Ben and Cleo", t: T(["110", "111", "011"]) },
  { name: "everybody can do all", t: T(["1111", "1111", "1111", "1111"]) },
  { name: "two tasks alike", t: T(["1101", "0011", "1110", "1111"]) },
  { name: "three with two tasks", t: T(["1100", "1100", "1100", "1111"]) },
];
const own = kept<{ t: boolean[][] }>({ t: GIVEN[0].t });
const PEOPLE = ["Ada", "Ben", "Cleo", "Dora", "Emil"];
const plural = (n: number, one: string) => `${n} ${n === 1 ? one : `${one}s`}`;

/** The reader's own table of people and tasks: all ways to give the tasks out (`count`), and the same ways with their signs (`signs`). */
export default function OwnTable({ show = "count" }: { show?: "count" | "signs" }) {
  const { t } = own.use();
  const [at, setAt] = useState(0);
  const n = t.length;
  const all = ways(t);
  const now = all.length ? at % all.length : -1;
  const way = all[now];
  const minus = all.filter((w) => sign(w) < 0).length;
  const plus = all.length - minus;
  const put = (t: boolean[][]) => {
    own.set({ t });
    setAt(0);
  };
  return (
    <>
      <p>
        {show === "count" ? "Touch a place in the table to change who can do what." : "This is your table again. You may change it here as well."} <Scrub value={n} min={1} max={5} px={26} label="How many people and tasks" on={(k) => put(Array.from({ length: k }, (_, i) => Array.from({ length: k }, (_, j) => t[i]?.[j] ?? true)))} />{" "}
        {n === 1 ? "person" : "people"}. Or begin with
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.t.join(";") === t.join(";"))} on={(i) => put(GIVEN[i].t)} label="A table to begin with" />
      <div className="duo">
        <div className="who" role="group" aria-label="Who can do which task" style={{ "--n": n } as React.CSSProperties}>
          <span />
          {t.map((_, j) => (
            <span key={j} className="who__task">
              {j + 1}
            </span>
          ))}
          {t.flatMap((r, i) => [
            <span key={i}>{PEOPLE[i]}</span>,
            ...r.map((can, j) => (
              <button key={`${i}${j}`} type="button" aria-pressed={can} aria-label={`${PEOPLE[i]} can do task ${j + 1}`} data-now={way?.[j] === i || undefined} onClick={() => put(t.map((q, k) => (k === i ? q.map((x, l) => (l === j ? !x : x)) : q)))}>
                {can ? 1 : 0}
              </button>
            )),
          ])}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          {show === "count" ? (
            <>
              <p className="big">{all.length ? `${plural(all.length, "way")} to give out the tasks. The permanent is ${all.length}.` : "Nobody can give out these tasks. The permanent is 0."}</p>
              {way && (
                <p>
                  Way {now + 1}: {way.map((i, j) => `${PEOPLE[i]}${j ? "" : " takes"} ${j + 1}`).join(", ")}. Its product is 1.
                </p>
              )}
            </>
          ) : (
            <>
              <p className="big">
                Without signs {plus} + {minus} = {all.length}. With signs {plus} − {minus} = {signed(plus - minus)}.
              </p>
              <p>
                {all.length === 0
                  ? "There is no way, and both sums are 0."
                  : minus
                    ? `The two sums differ by twice ${minus}, for ${minus === 1 ? "one product has" : `${minus} products have`} a minus in the determinant. So both are ${all.length % 2 ? "odd" : "even"}.`
                    : `No product has a minus here, so the two sums are equal.`}
              </p>
              {way && (
                <p>
                  Way {now + 1} is {sign(way) > 0 ? "an even permutation, with the sign +" : "an odd permutation, with the sign −"}.
                </p>
              )}
            </>
          )}
          {all.length > 1 && (
            <p className="hands__acts">
              <button type="button" className="drill__link" onClick={() => setAt(now + 1)}>
                Show the next way
              </button>
            </p>
          )}
        </div>
      </div>
    </>
  );
}
