"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { goal, sums } from "./near";

const N = 30;
const X = (n: number) => 30 + 14 * n;
/** Up means nearer to the truth: the number of right digits, as minus the logarithm of the relative error. */
const Y = (d: number) => 275 - 37 * Math.max(-3, d);

/** The sums of a series that diverges, and how near each of them comes. */
export default function Stop() {
  const [lam, setLam] = useState(5);
  const [n, setN] = useState(2);
  const F = goal(lam);
  const all = sums(lam, N);
  const good = all.map((s) => -Math.log10(Math.abs(s / F - 1)));
  const err = Math.abs(all[n - 1] / F - 1);
  const best = good.indexOf(Math.max(...good)) + 1;
  return (
    <>
      <p>
        We want <i>F</i>(<i>λ</i>) for <i>λ</i> = <Scrub value={lam} min={1} max={16} px={18} label="The large number" on={setLam} />, and add the first <Scrub value={n} min={1} max={N} px={12} label="How many terms are added" on={setN} /> {n === 1 ? "term" : "terms"} of the series.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 400" className="art art--square" role="img" aria-label={`For each number of terms how near the sum comes. With ${n} ${n === 1 ? "term" : "terms"} the error is ${100 * err < 0.005 ? "positive and below 0.005" : `about ${dec(100 * err, 2)}`} per cent.`}>
          <path className="axis" d={`M30 ${Y(0)}H456`} />
          {good.map((d, i) => (
            <path key={i} className={i + 1 === n ? "rl-b" : "rl-a"} style={{ strokeWidth: i + 1 === n ? 9 : 6 }} d={Math.abs(d) < 1e-9 ? `M${X(i + 1) - 5} ${Y(0)}h10` : `M${X(i + 1)} ${Y(0)}V${round(Y(d))}`} />
          ))}
        </svg>
        <Said tall="15em">
          <p className="big">
            The sum is {Math.abs(all[n - 1]) < 1000 ? dec(all[n - 1], 7) : "larger than 1000 in size"}.
          </p>
          <p>The true value is {dec(F, 7)}. The sum and the true value are never equal, even where the rounded numbers agree. Numbers with seven places are rounded.</p>
          <p>
            Each column stands for a number of terms. On the line the error is as large as the value itself. Above it the error is smaller, below it larger. Where one column ends a tenth of the picture higher than another, its error is about ten times smaller. At the bottom end the picture is cut: there the error is a thousand times the value or more.
          </p>
          <p>{n === best ? "No other number of terms does better here." : n < best ? "One can do better with more terms." : "You have gone too far. The errors are growing now."}</p>
        </Said>
      </div>
    </>
  );
}
