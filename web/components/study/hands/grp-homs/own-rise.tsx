"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";

const say = (p: number) => (p ? `${dec(Math.abs(p), Number.isInteger(+p.toFixed(6)) ? 0 : 1)} percent ${p > 0 ? "up" : "down"}` : "no change");
const factor = (p: number) => dec(1 + p / 100, Number.isInteger(+(p / 10).toFixed(9)) ? 1 : 2);
/** Two changes of a price, one after the other, as rises and as factors. */
export default function OwnRise() {
  const [[x, y], put] = useState([10, 20]);
  const both = x + y + (x * y) / 100;
  const back = (-100 * x) / (100 + x);
  const pct = (v: number) => `${v < 0 ? "−" : "+"}${Math.abs(v)}`;
  return (
    <>
      <p>
        A price changes by <Scrub value={x} min={-90} max={100} step={5} px={9} label="The first change in percent" show={pct} on={(v) => put([v, y])} /> percent, and then by <Scrub value={y} min={-90} max={100} step={5} px={9} label="The second change in percent" show={pct} on={(v) => put([x, v])} /> percent.
      </p>
      <div className="duo duo--even">
        <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
          <p className="lab">as rises</p>
          <p className="big">{say(both)}</p>
          <p>
            {x * y === 0
              ? "One of the two changes nothing. It is the neutral element 0."
              : `The sum alone would be ${say(x + y)}. The difference of ${dec(Math.abs((x * y) / 100), (x * y) % 100 ? 1 : 0)} percent comes from xy.`}
          </p>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
          <p className="lab">as factors</p>
          <p className="big">
            {factor(x)} · {factor(y)} = {dec((1 + x / 100) * (1 + y / 100), 4).replace(/0{1,3}$/, "")}
          </p>
          <p>{x ? `To undo the first change, divide by ${factor(x)}. This is ${Number.isInteger(+back.toFixed(9)) ? "" : "about "}${say(back)}.` : "There is nothing to undo."}</p>
        </div>
      </div>
    </>
  );
}
