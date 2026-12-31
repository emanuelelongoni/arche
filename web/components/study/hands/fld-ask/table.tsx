"use client";

import { useState } from "react";
import { Choose } from "../kit";
import "./ask.css";
import "../fld-between/between.css";

type C = [number, number];
const t = 2 ** (1 / 3);
const CUBE: C[] = [0, 1, 2].map((k) => [t * Math.cos((2 * Math.PI * k) / 3), t * Math.sin((2 * Math.PI * k) / 3)]);
const THREE: C[] = [1.356896, 1.692021, -3.048917].map((x) => [x, 0]);
const ROUND = [[0, 1, 2], [1, 2, 0], [2, 0, 1]];
const BACK = [[0, 2, 1], [1, 0, 2], [2, 1, 0]];
const CASES = [
  { name: <><i>x</i>³ − 2 over ℚ</>, roots: CUBE, rows: [...ROUND, ...BACK], says: "The equation for V of degree 6 is irreducible. So all six orders are allowed." },
  { name: <><i>x</i>³ − 2 over ℚ(√−3)</>, roots: CUBE, rows: ROUND, says: "The equation for V falls into two factors of degree 3. Only the roots of the factor with the root V give rows of the table." },
  { name: <><i>x</i>³ − 7<i>x</i> + 7 over ℚ</>, roots: THREE, rows: ROUND, says: "Here the six differences are the roots of two cubic equations already over ℚ." },
];
const TONE = ["ask__a", "ask__b", "ask__c"];

/** The six differences of three roots, and the order of the roots that each of them calls up. */
export default function Table() {
  const [i, setI] = useState(0);
  const [k, setK] = useState(0);
  const { roots, rows, says } = CASES[i];
  const all = [...ROUND, ...BACK];
  const v = (o: number[]): C => [roots[o[1]][0] - roots[o[2]][0], roots[o[1]][1] - roots[o[2]][1]];
  const far = Math.max(...all.map((o) => Math.hypot(...v(o))));
  const flat = roots.every((r) => !r[1]);
  const px = (o: number[]) => [110 + (90 * v(o)[0]) / far, 110 - (90 * v(o)[1]) / far];
  return (
    <>
      <Choose names={CASES.map((c) => c.name)} at={i} on={(j) => (setI(j), setK(0))} label="The equation" />
      <p>Tap one of the full points. Its <i>V</i> is the second root minus the third.</p>
      <div className="duo">
        <svg viewBox={flat ? "0 70 220 80" : "0 0 220 220"} className="art" style={{ maxWidth: 280 }} role="group" aria-label="The values of V in the plane of the complex numbers">
          <path d={`M4 110H216${flat ? "M110 74V146" : "M110 4V216"}`} className="btw__axis" />
          {all.map((o, j) => {
            const [x, y] = px(o);
            const ok = rows.includes(o);
            return ok ? (
              <g key={j} className="btw__tap" role="button" tabIndex={0} aria-pressed={j === k} aria-label={`Value ${j + 1}`} onClick={() => setK(j)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), setK(j))}>
                <circle cx={x} cy={y} r={15} fill="transparent" />
                <circle cx={x} cy={y} r={j === k ? 9 : 6} className="btw__root" />
              </g>
            ) : <circle key={j} cx={x} cy={y} r={5} className="btw__open" />;
          })}
        </svg>
        <table className="ask__table" aria-live="polite">
          <tbody>
            {rows.map((o, j) => (
              <tr key={j} data-on={j === k || undefined}>
                {o.map((r, c) => <td key={c}><svg width="26" height="26" viewBox="0 0 26 26" role="img" aria-label={["first colour", "second colour", "third colour"][r]}><circle cx={13} cy={13} r={9} className={TONE[r]} /></svg></td>)}
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      <p className="big">{rows.length} rows, so {rows.length} symmetries.</p>
      <p>{says}</p>
    </>
  );
}
