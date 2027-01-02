"use client";

import { Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { upTo } from "../nt-division/whole";
import { between } from "./number";
import "./approx.css";

const own = kept<{ d: number[]; last: [number, number] | null }>({ d: [1, 2, 3, 2], last: null });
const TOP = 6;
const [W, L, R] = [600, 20, 580];

/** The first digits of a number, chosen by the reader. Each line shows where the numbers with these digits lie, and turns round. */
export default function OwnDigits() {
  const { d, last } = own.use();
  const put = (i: number, v: number) => own.set({ d: d.map((x, j) => (j === i ? v : x)), last: [i, Math.sign(v - d[i])] });
  /** The scale of the line i: all numbers from 0 to 7, then those with the first i digits. */
  const scale = (i: number): [number, number] => (i ? between(d.slice(0, i)) : [0, TOP + 1]);
  const x = (i: number, v: number) => {
    const [lo, hi] = scale(i);
    return Number((L + ((v - lo) / (hi - lo)) * (R - L)).toFixed(1));
  };
  const y = (i: number) => 26 + i * 88;
  const [lo, hi] = between(d);
  const same = (n: number) => dec(n, 5);
  return (
    <>
      <p>
        A number begins with the digits{" "}
        {d.map((v, i) => (
          <span key={i}>
            {i > 0 && (i === 1 ? "; " : ", ")}
            <Scrub value={v} min={i ? 1 : 0} max={TOP} px={26} label={`The digit at the place ${i}`} on={(to) => put(i, to)} />
          </span>
        ))}
        . Make one of them larger, and watch where the number goes.
      </p>
      <div className="duo">
        <svg viewBox={`0 0 ${W} 372`} className="art" role="img" aria-label={`The numbers with these digits lie between ${same(lo)} and ${same(hi)}`}>
          {d.map((v, i) => {
            const cell = (c: number) => between([...d.slice(0, i), c]).map((e) => x(i, e));
            const [a, b] = cell(v);
            return (
              <g key={i}>
                {i < d.length - 1 && <path className="nt-funnel" d={`M${a} ${y(i) + 30}H${b}L${R} ${y(i + 1)}H${L}Z`} />}
                <rect className="nt-band" x={L} y={y(i)} width={R - L} height={30} />
                <rect className="nt-span" x={a} y={y(i)} width={Math.max(2, b - a)} height={30} />
                {upTo(TOP + 1).map((c) => {
                  if (i && !c) return null;
                  const [p, q] = cell(c);
                  return (
                    <g key={c}>
                      <path className="axis" d={`M${p} ${y(i)}v30M${q} ${y(i)}v30`} />
                      {q - p > 24 && (
                        <text x={(p + q) / 2} y={y(i) + 21} className={c === v ? "num--goal" : undefined}>
                          {c}
                        </text>
                      )}
                    </g>
                  );
                })}
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">
            Between {same(lo)} and {same(hi)}.
          </p>
          <p>
            {last && last[1]
              ? `You made the digit at the place ${last[0]} ${last[1] > 0 ? "larger" : "smaller"}, and the number became ${last[1] > 0 === (last[0] % 2 === 0) ? "larger" : "smaller"}. The place ${last[0]} is ${last[0] % 2 ? "odd, so it stands under an odd number of fraction bars" : last[0] ? "even, so the two turns cancel" : "even, and it stands under no fraction bar"}.`
              : "Every line has its own scale, with the smaller numbers always at the left. In the first and the third the digits grow to the right, in the second and the fourth to the left."}
          </p>
          <p>Whatever digits follow, the number stays between these two bounds.</p>
        </div>
      </div>
    </>
  );
}
