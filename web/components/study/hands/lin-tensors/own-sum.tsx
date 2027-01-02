"use client";

import { Fragment } from "react";
import { Choose, kept } from "../kit";
import { say } from "../lin-det/parts";
import { OwnTable, Ratio } from "../lin-shared/parts";
import { QQ } from "../lin-shared/exact";
import { shortest } from "./tables";
import "./own-sum.css";

const GIVEN = [
  { name: "adding", C: [[2, 3, 4], [3, 4, 5], [4, 5, 6]] },
  { name: "multiplying", C: [[1, 2, 3], [2, 4, 6], [3, 6, 9]] },
  { name: "1 on the diagonal", C: [[1, 0, 0], [0, 1, 0], [0, 0, 1]] },
  { name: "a chessboard", C: [[1, 0, 1], [0, 1, 0], [1, 0, 1]] },
];
const own = kept({ C: GIVEN[0].C });
const WORDS = ["no", "one", "two", "three"];

/** The reader's own table with three rows and columns, as a shortest sum of products of a column and a row. */
export default function OwnSum() {
  const { C } = own.use();
  const parts = shortest(C);
  const r = parts.length;
  return (
    <>
      <p>Change the numbers, or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.C.join() === C.join())} on={(i) => own.set({ C: GIVEN[i].C })} label="A table to begin with" />
      <div className="sums">
        <OwnTable of={C} on={(C) => own.set({ C })} />
        <span className="sums__is">=</span>
        {r ? (
          parts.map(({ column, row }, k) => (
            <Fragment key={k}>
              {k > 0 && <span className="sums__is">+</span>}
              <span className="sums__one">
                {row.map((v, j) => (
                  <b key={j} className="sums__row" style={{ gridArea: `1 / ${j + 2}` }}>
                    <Ratio v={v} />
                  </b>
                ))}
                {column.map((v, i) => (
                  <b key={i} className="sums__col" style={{ gridArea: `${i + 2} / 1` }}>
                    <Ratio v={[v, 1]} />
                  </b>
                ))}
                {column.flatMap((a, i) =>
                  row.map((x, j) => (
                    <span key={`${i}${j}`} style={{ gridArea: `${i + 2} / ${j + 2}` }}>
                      <Ratio v={QQ.mul([a, 1], x)} />
                    </span>
                  )),
                )}
              </span>
            </Fragment>
          ))
        ) : (
          <span className="sums__is">0</span>
        )}
      </div>
      <div aria-live="polite" className="sums__say">
        <p className="big">{r ? `${WORDS[r][0].toUpperCase()}${WORDS[r].slice(1)} product${r > 1 ? "s" : ""}, and fewer will not do.` : "The table 0 is the sum of no products."}</p>
        <p>
          {r === 3
            ? "No table with three rows needs more. Can you change one number so that two are enough?"
            : r === 2
              ? "The two columns at the left edges are independent, and so are the two rows at the top. Can you change one number so that three are needed?"
              : r === 1
                ? "All rows are multiples of one row. Change any single number, and see whether this survives."
                : say("Change one number, and one product is needed.")}
        </p>
      </div>
    </>
  );
}
