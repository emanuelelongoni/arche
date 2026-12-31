"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { apart, exact } from "./walk";

const N = 70;
const X = (n: number) => 250 + n * 2.9;
const Y = (d: number) => 330 - 480 * d;
const at = (v: number, r = 84): [number, number] => [round(112 + r * Math.sin(2 * Math.PI * v)), round(150 - r * Math.cos(2 * Math.PI * v))];

/** Two starts that differ by almost nothing, under a rule that is carried out exactly. */
export default function Twins() {
  const [kind, setKind] = useState(0);
  const [z, setZ] = useState(6);
  const [n, setN] = useState(0);
  // One tenth and the number a computer stores for it; or 0.123 and a number a little greater, doubled or turned.
  const q = kind === 0 ? 10n * 2n ** 55n : 10n ** 40n;
  const a = kind === 0 ? 2n ** 55n : 123n * 10n ** 37n;
  const b = kind === 0 ? 36028797018963970n : a + 10n ** BigInt(40 - z);
  const turn = kind === 2 ? 4142135623730950488016887242096980785697n : undefined;
  const [u, v] = [exact(a, q, N, turn), exact(b, q, N, turn)];
  const d = u.map((x, i) => apart(x, v[i], q));
  const far = d.findIndex((x) => x >= 0.25);
  const part = (x: bigint) => Number((x * 10n ** 15n) / q) / 1e15;
  const [p, r] = [at(part(u[n])), at(part(v[n]))];
  return (
    <>
      <Choose names={["¹⁄₁₀ and the computer", "doubling", "turning by √2"]} at={kind} on={setKind} label="The rule and the two starts" />
      <p>
        {kind > 0 && (
          <>
            One start is 0.123, the other is greater by a 1 at the place <Scrub value={z} min={2} max={18} px={10} label="The decimal place at which the starts differ" on={setZ} /> after the point.{" "}
          </>
        )}
        Look after <Scrub value={n} min={0} max={N} px={5} label="The number of steps" on={setN} /> steps.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 360" className="art art--square" role="img" aria-label="Left the two points on the circle, right their distance in the course of time">
          <circle className="rl-thin" cx={112} cy={150} r={84} fill="none" />
          <circle className="rl-dot--b" cx={r[0]} cy={r[1]} r={9} />
          <circle className="rl-dot--a" cx={p[0]} cy={p[1]} r={5} />
          <path className="axis" d={`M${X(0)} ${Y(0)}H${X(N)}M${X(0)} ${Y(0)}V${Y(0.52)}`} />
          <path className="rl-dash" d={`M${X(0)} ${Y(0.25)}H${X(N)}`} />
          <text x={X(0) - 10} y={Y(0.25) + 5} textAnchor="end">¼</text>
          <text x={X(0) - 10} y={Y(0.5) + 5} textAnchor="end">½</text>
          <text x={X(N)} y={Y(0) + 24} textAnchor="end">steps</text>
          <text x={X(0)} y={Y(0.52) - 8} textAnchor="middle">distance</text>
          <path className="rl-a" d={"M" + d.map((x, i) => `${round(X(i))} ${round(Y(x))}`).join("L")} />
          <circle className="rl-dot--b" cx={round(X(n))} cy={round(Y(d[n]))} r={6} />
        </svg>
        <Said tall="14em">
          <p className="big">{far < 0 ? "They stay as close as they were." : `At least a quarter apart for the first time after ${far} ${far === 1 ? "step" : "steps"}.`}</p>
          <p>
            Rounded to five decimals, {kind === 0 ? "the true tenth" : "the first"} is now at {dec(part(u[n]), 5)} and {kind === 0 ? "the computer" : "the second"} at {dec(part(v[n]), 5)}. {d[n] < 1e-4 ? `Before rounding they are about ${d[n].toExponential(1).replace("e-", " · 10^−")} apart.`.replace(/10\^−(\d+)/, (_, e: string) => "10⁻" + [...e].map((c) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[Number(c)]).join("")) : `Before rounding they are about ${dec(d[n], 4)} apart.`}
          </p>
          <p>{kind === 0 ? "Go to the step 55. Which of the two is the orbit of ¹⁄₁₀, and which is only the orbit of the stored number?" : kind === 1 ? "Move the difference one place further to the right. How many steps do you gain?" : "Under the exact turn by √2 every orbit comes near every place, and still the distance never changes. The tool turns by √2 with 40 decimals."}</p>
        </Said>
      </div>
    </>
  );
}
