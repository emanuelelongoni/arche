"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { q } from "../lin-shared/exact";
import { Combination, Ratio } from "../lin-shared/parts";
import "./names.css";

/** Values for one, two or three vectors of the plane: too few demands, just enough, or one too many. */
export default function ThreeValues() {
  const [count, setCount] = useState(2);
  const [third, setThird] = useState([1, 1]);
  const [r, setR] = useState([2, 3, 6]);
  const [p, s] = third;
  const must = p * r[0] + s * r[1];
  const names = ["(1, 0)", "(0, 1)"];
  const value = (i: number) => <Scrub value={r[i]} min={-9} max={9} label={`The value at vector ${i + 1}`} on={(v) => setR(r.map((o, k) => (k === i ? v : o)))} />;
  const coordinate = (i: number) => <Scrub value={third[i]} min={-3} max={3} px={20} label={`The third vector, number ${i + 1}`} on={(v) => setThird(third.map((o, k) => (k === i ? v : o)))} />;
  return (
    <>
      <p>Demand values of a linear map from the plane to the numbers. How many vectors do you want to decide?</p>
      <Choose names={["one", "two", "three"]} at={count} on={setCount} label="How many demands" />
      <div className="duo duo--even">
        <div className="asked">
          {names.slice(0, count + 1).map((n, i) => (
            <p key={n}>
              <i>T</i>
              {n} = {value(i)}
            </p>
          ))}
          {count === 2 && (
            <p>
              <i>T</i>({coordinate(0)}, {coordinate(1)}) = {value(2)}
            </p>
          )}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
          <p className="big">{count === 0 ? "There are many such maps." : count === 1 || must === r[2] ? "There is exactly one such map." : "There is no such map."}</p>
          {count === 0 ? (
            <p>The value at (0, 1) is still open. Any number will do.</p>
          ) : count === 1 ? (
            <p>
              It is <i>T</i>(<i>x</i>, <i>y</i>) = <Combination of={[{ c: q(r[0]), v: <i>x</i> }, { c: q(r[1]), v: <i>y</i> }]} />.
            </p>
          ) : (
            <p>
              The third vector is {p || s ? <Combination of={[{ c: q(p), v: "(1, 0)" }, { c: q(s), v: "(0, 1)" }]} /> : "0, the empty combination"}. So its value has to be {p || s ? <>{signed(p)} · {r[0] < 0 ? `(${signed(r[0])})` : r[0]} + {s < 0 ? `(${signed(s)})` : s} · {r[1] < 0 ? `(${signed(r[1])})` : r[1]} = </> : ""}
              <Ratio v={q(must)} />. {must === r[2] ? "That is what you demand, so the third demand adds nothing." : `You demand ${signed(r[2])}.`}
            </p>
          )}
        </div>
      </div>
    </>
  );
}
