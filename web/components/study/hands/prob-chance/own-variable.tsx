"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { gcd } from "../numbers";
import { Fr, Say } from "../prob-shared/parts";
import { alike, law, mixed, opposed } from "./variable";
import "./chance.css";

const Part = ({ n }: { n: number }) => <Fr n={n / gcd(n, 6)} d={6 / gcd(n, 6)} />;

/** The reader's own variable on the six sides of a die, a second one with the same law, and what becomes of the sum. */
export default function OwnVariable() {
  const [x, put] = useState([0, 1, 1, 2, 4, 4]);
  const [how, choose] = useState(1);
  const [turn, next] = useState(0);
  const y = how === 0 ? x : how === 1 ? opposed(x) : mixed(x, turn);
  const sum = x.map((v, i) => v + y[i]);
  const sums = law(sum);
  const top = Math.max(...sums.map((s) => s.many));
  const equal = x.filter((v, i) => v === y[i]).length;
  const total = sum.reduce((a, b) => a + b, 0);
  const g = gcd(total, 6) || 1;
  const count = alike(x);
  return (
    <>
      <div className="pc-table" role="table" aria-label="The six sides, your variable X, the variable Y, and their sum">
        <div role="row">
          <span role="rowheader">side</span>
          {x.map((_, i) => <span role="cell" key={i} className="pc-quiet">{i + 1}</span>)}
        </div>
        <div role="row">
          <span role="rowheader">your X</span>
          {x.map((v, i) => (
            <span role="cell" key={i}>
              <Scrub value={v} min={0} max={6} px={18} label={`X for the side ${i + 1}`} on={(w) => put(x.map((u, j) => (j === i ? w : u)))} />
            </span>
          ))}
        </div>
        <div role="row">
          <span role="rowheader">Y</span>
          {y.map((v, i) => <span role="cell" key={i}>{v}</span>)}
        </div>
        <div role="row" className="pc-sum">
          <span role="rowheader">X + Y</span>
          {sum.map((v, i) => <span role="cell" key={i}>{v}</span>)}
        </div>
      </div>
      <Choose names={["Y is X itself", "large meets small", "some other order"]} at={how} on={(i) => { if (i === 2 && how === 2) next(turn + 1); choose(i); }} label="How the numbers of Y lie on the sides" />
      <div className="duo">
        <svg viewBox="0 0 330 190" className="art" role="img" aria-label={`The law of X + Y: ${sums.map((s) => `${s.value} with ${s.many} of 6`).join(", ")}`}>
          <path className="pc-floor" d="M8 160H322" />
          {sums.map((s) => <rect key={s.value} className="pc-heap" x={13 + 24 * s.value} width={18} y={160 - (130 * s.many) / 6} height={(130 * s.many) / 6} rx={2} />)}
          {Array.from({ length: 13 }, (_, i) => <text key={i} className={`pc-tick${sums.some((s) => s.value === i) ? " pc-tick--on" : ""}`} x={22 + 24 * i} y={180}>{i}</text>)}
          <path className="pc-mean" d={`M${22 + 4 * total} 22V160`} />
        </svg>
        <Say tall={9.5} narrow={14.5}>
          <p className="big">
            {sums.length === 1 ? `The sum is always ${sums[0].value}.` : `The sum takes ${sums.length} values, the most frequent with the chance `}
            {sums.length > 1 && <><Part n={top} />.</>}
          </p>
          <p>
            X and Y have the same law, and they are equal with the chance <Part n={equal} />. The dashed line is the average of the sum, <Fr n={total / g} d={6 / g} />. It {how === 0 ? "will stay" : "stays"} where it is, however you deal out Y.
          </p>
          <p>{count === 1 ? "Yours is the only variable with its law, for it is constant." : `In all ${count} variables on the die have the law of yours.`}</p>
        </Say>
      </div>
    </>
  );
}
