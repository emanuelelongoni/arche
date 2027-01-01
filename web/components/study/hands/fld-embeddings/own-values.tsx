"use client";

import { ROOTS, SIGNS, images, said, value, zero, type Four } from "../fld-shared/four";
import { PullFour, ownFour } from "../fld-shared/own-four";
import { dec } from "../numbers";
import "../fld-shared/tables.css";

const own = ownFour([1, 2, 0, 1]);
const GIVEN: { name: string; a: Four }[] = [
  { name: "1 + 2√2 + √6", a: [1, 2, 0, 1] },
  { name: "√2 + √3", a: [0, 1, 1, 0] },
  { name: "2 − 3√6", a: [2, 0, 0, -3] },
  { name: "4", a: [4, 0, 0, 0] },
];
const [W, H, LOW] = [440, 200, 146];
const TOP = [62, 168, 272, 378];

/** The reader's own number in the field of √2 and √3, and its values under the four embeddings. */
export default function OwnValues() {
  const { a } = own.use();
  const all = images(a);
  const most = Math.max(1, ...all.map(({ at }) => Math.abs(value(at))));
  const x = (v: number) => W / 2 + (v / most) * 196;
  const d = all.length;
  const only = a.findIndex((n, i) => i > 0 && n);
  return (
    <>
      <PullFour own={own} max={9} given={GIVEN}>
        Above are the four embeddings, named by the signs that √2 and √3 get. Below lie its values.
      </PullFour>
      <div className="duo">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label={`${d} different ${d === 1 ? "value" : "values"}: ${all.map(({ at }) => dec(value(at))).join(", ")}`}>
          <path className="axis" d={`M10 ${LOW}H${W - 10}M${W / 2} ${LOW - 6}V${LOW + 6}`} />
          {all.map(({ at, by }, i) =>
            by.map((k) => <path key={`${i},${k}`} className={`hop hop-${by.length > 1 ? "b" : "a"}`} d={`M${TOP[k]} 44L${x(value(at)).toFixed(1)} ${LOW}`} />),
          )}
          {SIGNS.map(([s, t], k) => (
            <text key={k} x={TOP[k]} y={30} className="cap" style={{ fontSize: 26 }}>
              {s > 0 ? "+" : "−"} {t > 0 ? "+" : "−"}
            </text>
          ))}
          {all.map(({ at, by }, i) => (
            <g key={i}>
              <circle cx={x(value(at)).toFixed(1)} cy={LOW} r={by.length > 1 ? 11 : 8} className="dot-a" />
            </g>
          ))}
          <text x={W / 2} y={LOW + 32}>
            0
          </text>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{d === 4 ? "Four different values." : d === 2 ? "Two values, each taken twice." : "One value, taken four times."}</p>
          <p>
            {all.map(({ at }, i) => (
              <span key={i}>
                <span className="keep">{said(at)}</span>
                {i < d - 1 ? "; " : "."}
              </span>
            ))}
          </p>
          <p>
            {d === 4
              ? "So your number has degree 4, and it generates the whole field. No two embeddings agree on it."
              : d === 2
                ? `So your number has degree 2. It lies in the field of ${ROOTS[only]}, and two embeddings that agree on ${ROOTS[only]} cannot be told apart by it.`
                : zero(a)
                  ? "Every embedding sends 0 to 0."
                  : "Every embedding fixes the rational numbers. So your number says nothing about the embeddings."}
          </p>
        </div>
      </div>
    </>
  );
}
