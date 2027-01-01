"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { gcd } from "../numbers";
import { Fr, Say, about } from "../prob-shared/parts";
import { clash, list } from "./primes";
import "../prob-chance/chance.css";
import "./independence.css";

const Q = [3, 5, 7];
const Part = ({ n, d }: { n: number; d: number }) => (n === 0 ? <>0</> : <Fr n={n / gcd(n, d)} d={d / gcd(n, d)} />);

/** Divisible by 2, and divisible by another prime: a uniform draw from a list beside the draw from all numbers with weights like n to the minus s. */
export default function OwnPrimes() {
  const [all, kind] = useState(0);
  const [N, upTo] = useState(10);
  const [s, slope] = useState(15);
  const [at, choose] = useState(0);
  const q = Q[at];
  const c = list(N, q);
  const pow = (p: number) => p ** (-s / 10);
  const even = all ? pow(2) : c.a / N;
  const inside = all ? pow(q) : c.a ? c.both / c.a : 0;
  const outside = all ? pow(q) : (c.b - c.both) / (N - c.a);
  const H = 170;
  const x = 15 + 300 * (1 - even);
  const bad = clash(N);
  return (
    <>
      <Choose names={["a list, all alike", "all numbers"]} at={all} on={kind} label="Which draw" />
      <p>
        {all ? (
          <>The number <i>n</i> has a weight like one divided by <i>n</i> to the power <Scrub value={s} min={11} max={40} px={10} label="The power s" show={(v) => (v / 10).toFixed(1)} on={slope} />.</>
        ) : (
          <>I draw from 1 to <Scrub value={N} min={1} max={60} px={10} label="The end of the list" on={upTo} />, all with the same chance.</>
        )}
      </p>
      <Choose names={Q.map((p) => `2 and ${p}`)} at={at} on={choose} label="Which two primes" />
      <div className="duo">
        <svg viewBox="0 0 330 212" className="art" role="img" aria-label={`Two columns, odd and even. The multiples of ${q} fill ${about(100 * outside, 1)} per cent of the odd and ${about(100 * inside, 1)} per cent of the even numbers.`}>
          <rect className="pc-cell" x={15} y={10} width={300} height={H} />
          <rect className="pc-heap" x={15} y={10 + H * (1 - outside)} width={x - 15} height={H * outside} />
          <rect className="pc-heap" x={x} y={10 + H * (1 - inside)} width={315 - x} height={H * inside} />
          <path className="pi-line" d={`M${x} 10v${H}`} />
          <text className="pc-tick" x={(15 + x) / 2} y={202}>odd</text>
          {even > 0.05 && <text className="pc-tick" x={(x + 315) / 2} y={202}>even</text>}
        </svg>
        <Say tall={12} narrow={19}>
          <p className="big">{all ? "The line runs through, always." : c.free ? "The line runs through." : "There is a step."}</p>
          {all ? (
            <p>
              Even with the chance {about(pow(2), 3)}, a multiple of {q} with {about(pow(q), 3)}, and both with {about(pow(2 * q), 3)}, which is exactly the product.
            </p>
          ) : (
            <p>
              Even with the chance <Part n={c.a} d={N} />, a multiple of {q} with <Part n={c.b} d={N} />, both with <Part n={c.both} d={N} />. The product is <Part n={c.a * c.b} d={N * N} />.
            </p>
          )}
          <p>{all ? "And so it is for every pair of primes, and for all primes together." : N < 3 ? "The list is too short for two primes." : `Odd primes up to ${N} that know something about the 2: ${bad.slice(0, 8).join(", ")}${bad.length > 8 ? ", …" : ""}.`}</p>
        </Say>
      </div>
    </>
  );
}
