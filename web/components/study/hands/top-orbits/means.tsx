"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Act, Said, round } from "../ana-shared/plot";
import { means } from "./walk";

const X = (u: number) => 40 + (u - 0.5) * 72;
const Y = (v: number) => 420 - (v - 0.5) * 72;

/** Two numbers are replaced by their ordinary and their harmonic mean. */
export default function Means() {
  const [a, setA] = useState(1);
  const [b, setB] = useState(5);
  const [n, setN] = useState(0);
  const all: [number, number][] = [[a, b]];
  while (all.length <= n) all.push(means(all[all.length - 1]));
  const [u, v] = all[n];
  const p = a * b;
  const put = (f: () => void) => {
    f();
    setN(0);
  };
  const lo = Math.max(0.5, p / 6);
  const curve = "M" + Array.from({ length: 81 }, (_, i) => lo + ((Math.min(6, p / 0.5) - lo) * i) / 80).map((x) => `${round(X(x))} ${round(Y(p / x))}`).join("L");
  return (
    <>
      <p>
        Begin with <Scrub value={a} min={1} max={6} px={24} label="The first number" on={(v) => put(() => setA(v))} /> and <Scrub value={b} min={1} max={6} px={24} label="The second number" on={(v) => put(() => setB(v))} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 450" className="art art--square" role="img" aria-label={`The pairs on the curve on which the product is ${p}`}>
          <path className="axis" d={`M${X(0.5)} ${Y(0.5)}H${X(6.1)}M${X(0.5)} ${Y(0.5)}V${Y(6.1)}`} />
          <path className="rl-dash" d={`M${X(0.5)} ${Y(0.5)}L${X(6)} ${Y(6)}`} />
          <path className="rl-a" d={curve} />
          {all.map(([x, y], i) => i > 0 && <path key={i} className="rl-thin" d={`M${round(X(all[i - 1][0]))} ${round(Y(all[i - 1][1]))}L${round(X(x))} ${round(Y(y))}`} />)}
          {all.map(([x, y], i) => (
            <circle key={i} className={i === n ? "rl-dot--b" : "rl-dot--a"} cx={round(X(x))} cy={round(Y(y))} r={i === n ? 7 : 4.5} />
          ))}
        </svg>
        <Said tall="14em">
          <p className="big">
            {u.toFixed(9).replace(/0+$/, "").replace(/\.$/, "")} and {v.toFixed(9).replace(/0+$/, "").replace(/\.$/, "")}
          </p>
          <p>
            Their product is {Number((u * v).toFixed(9))}. Their difference is {Math.abs(u - v) < 1e-9 ? "smaller than a thousand-millionth" : Number(Math.abs(u - v).toPrecision(3)).toString().replace(/e-(\d+)/, " · 10^−$1")}.
          </p>
          <p>{a === b ? "This pair stays where it is." : n === 0 ? "Where on the curve will it end? Say it before you take a step." : u.toFixed(9) !== v.toFixed(9) ? "Compare the difference with the one before." : "The numbers agree as far as they are shown. Which number is this? Only the first pair was needed."}</p>
          <p className="hands__acts">
            <Act on={() => setN(n + 1)} off={n > 5 || a === b}>
              Take a step
            </Act>
            {n > 0 && <Act on={() => setN(0)}>Begin again</Act>}
          </p>
        </Said>
      </div>
    </>
  );
}
