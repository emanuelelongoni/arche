"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { roots } from "../fld-adjoin/quartic-roots";
import { EXPRESSIONS, GROUPS, ask, pairing } from "./ask";
import "../fld-between/between.css";

const SQUARE = roots(0, 0, -2);
/** Which root of x⁴ − 2 lies opposite to the first one. */
const OPPOSITE = [1, 2, 3].find((k) => Math.hypot(SQUARE[0][0] + SQUARE[k][0], SQUARE[0][1] + SQUARE[k][1]) < 1e-9)!;
const EQUATIONS = [
  { name: "x⁴ + 8x + 12", r: roots(0, 8, 12), g: GROUPS[1].has, size: 12 },
  { name: "x⁴ + 8x − 12", r: roots(0, 8, -12), g: GROUPS[0].has, size: 24 },
  { name: "x⁴ − 2", r: SQUARE, g: (s: number[]) => pairing(s, OPPOSITE) === OPPOSITE, size: 8 },
];
/** The reader asks a quartic with an expression in its roots and sees the values and the orbits. */
export default function Expression() {
  const [e, setE] = useState(0);
  const [i, setI] = useState(0);
  const { r, g, size } = EQUATIONS[e];
  const { list, values, orbits } = ask(i, r, g);
  const far = Math.max(1, ...list.map(({ at }) => Math.hypot(...at)));
  const px = ([x, y]: number[]) => [120 + (104 * x) / far, 116 - (104 * y) / far];
  const clear = values === list.length;
  return (
    <>
      <Choose names={EQUATIONS.map((q) => <i key={q.name}>{q.name}</i>)} at={e} on={setE} label="The polynomial" />
      <Choose names={EXPRESSIONS.map((q) => <i key={q.name}>{q.name}</i>)} at={i} on={setI} label="The expression" />
      <div className="duo">
        <svg viewBox="0 0 240 232" className="art btw__small" style={{ maxWidth: 280 }} role="img" aria-label={`${values} different values in the plane of the complex numbers`}>
          <path d="M120 6V226M8 116H232" className="btw__axis" />
          {list.map((v, k) => <circle key={k} cx={px(v.at)[0].toFixed(1)} cy={px(v.at)[1].toFixed(1)} r={v.orbit % 2 ? 8 : 6} className={v.orbit % 2 ? "btw__open" : "btw__root"} />)}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p className="big">{list.length} expressions, {values} different {values === 1 ? "value" : "values"}.</p>
          {i === 0 && e < 2 && list.every((v) => Math.abs(v.at[1]) < 1e-6) && <p>They are approximately {list.map((v) => v.at[0].toFixed(3).replace("-", "−")).join(", ")}.</p>}
          <p>
            {clear
              ? orbits.length === 1
                ? `Their polynomial of degree ${list.length} is irreducible over ℚ: the ${size} symmetries carry each expression to every other one.`
                : `Their polynomial of degree ${list.length} has factors of the degrees ${orbits.join(" and ")} over ℚ. These are the orbits of the ${size} symmetries.`
              : `Some different expressions have the same value. If such a value lies in ℚ, the ${size} symmetries permute the expressions with this value among themselves, but need not keep each one.`}
          </p>
        </div>
      </div>
    </>
  );
}
