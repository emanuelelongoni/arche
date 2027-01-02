"use client";

import { useRef, useState } from "react";
import { Scrub, place } from "../kit";
import { upTo } from "../grp-permutations/perm";
import { factors, tested } from "./orders";
import { Raised } from "./raised";
import "./classification.css";

const TO = 200;
const ALL = upTo(TO + 1).map((n) => (n > 1 ? tested(n) : null));
const KEY = [1, 2, 3, 4, 0].map((t) => [t, ALL.filter((v) => v?.test === t).length] as const);
const times = (n: number) => factors(n).map(([p, a]) => `${p}${a > 1 ? `^${a}` : ""}`).join(" · ");
const half = (k: number) => upTo(k).reduce((x, i) => x * (i + 1), 1) / 2;

/** The numbers up to two hundred, each with the first test that it does not pass. */
export default function Sieve() {
  const [n, set] = useState(96);
  const svg = useRef<SVGSVGElement>(null);
  const v = ALL[n]!;
  const at = (k: number) => [((k - 1) % 20) * 33, Math.floor((k - 1) / 20) * 33];
  const [x, y] = at(n);
  return (
    <>
      <p>
        Could a simple group that is not abelian have <Scrub value={n} min={2} max={TO} px={9} label="The order" on={set} /> elements? Press any place.
      </p>
      <svg
        ref={svg}
        viewBox="0 0 660 330"
        className="sieve"
        role="img"
        aria-label="The numbers from 1 to 200, coloured by the first test that they do not pass"
        onClick={(e) => {
          const at = place(svg.current!, e);
          const k = Math.floor(at.y / 33) * 20 + Math.floor(at.x / 33) + 1;
          if (k > 1 && k <= TO) set(k);
        }}
      >
        {ALL.map((w, k) => w && <rect key={k} data-t={w.test} x={at(k)[0] + 1.5} y={at(k)[1] + 1.5} width={30} height={30} rx={5} />)}
        <rect className="sieve__now" x={x + 1.5} y={y + 1.5} width={30} height={30} rx={5} />
      </svg>
      <p className="key">
        {KEY.map(([t, k]) => (
          <span key={t}>
            <i data-t={t} />
            {t ? `test ${t}` : "passes"}: {k}
          </span>
        ))}
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        <p className="big">
          {n}
          {times(n) !== String(n) && <Raised>{` = ${times(n)}`}</Raised>}: {v.test ? `test ${v.test} says no.` : "no test says no."}
        </p>
        <p>
          {v.test === 0 && "This does not mean that there is a simple group. It means that one has to look more closely."}
          {v.test === 1 && "The order is a power of a prime."}
          {v.test === 2 && "The order is twice an odd number."}
          {v.test === 3 && `The only number of Sylow ${v.p}-subgroups that is allowed is 1. So this subgroup is normal.`}
          {v.test === 4 && `For the prime ${v.p} the number of Sylow subgroups could only be ${v.ks.join(" or ")}. But ${n} does not divide ${v.ks.map((k) => `${k}!/2 = ${half(k)}`).join(" or ")}.`}
        </p>
        <p>The number in each colour tells how many of the orders up to 200 fail this test and none before it.</p>
      </div>
    </>
  );
}
