"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { EQUATIONS, PRIMES, pattern } from "./ask";
import "../fld-between/between.css";

const say = (d: number[]) => d.join(" + ");

/** The reader goes through the primes and collects the cycles that they show, in the order in which they were met. */
export default function Primes() {
  const [e, setE] = useState(0);
  const [k, setK] = useState(1);
  const [seen, setSeen] = useState<number[]>([1]);
  const { f, group } = EQUATIONS[e];
  const p = PRIMES[k];
  const now = pattern(f, p);
  const go = (j: number) => (setK(j), setSeen([...new Set([...seen, j])]));
  const found = new Map<string, number>();
  for (const j of seen) {
    const d = pattern(f, PRIMES[j]);
    if (d && !found.has(say(d))) found.set(say(d), PRIMES[j]);
  }
  const radius = (n: number) => (n === 1 ? 0 : 10 + 6 * n);
  const width = (now ?? []).reduce((s, d) => s + 2 * radius(d) + 34, 0);
  let x = 170 - width / 2;
  return (
    <>
      <Choose names={EQUATIONS.map((q) => <i key={q.name}>{q.name}</i>)} at={e} on={(j) => (setE(j), setK(1), setSeen([1]))} label="The polynomial" />
      <p>Modulo the prime <Scrub value={k} min={0} max={PRIMES.length - 1} show={(j) => PRIMES[j]} label="The prime" on={go} />:</p>
      <svg viewBox="0 0 340 110" className="art" role="img" aria-label={now ? `Cycles of the lengths ${now.join(", ")}` : "No picture, since some roots coincide"}>
        {(now ?? []).map((d, i) => {
          const r = radius(d);
          const c = x + 17 + r;
          x += 2 * r + 34;
          const at = (j: number) => { const w = (2 * Math.PI * j) / d - Math.PI / 2; return [c + r * Math.cos(w), 55 + r * Math.sin(w)]; };
          return (
            <g key={i}>
              {d > 1 && Array.from({ length: d }, (_, j) => {
                const [[a, b], [u, v]] = [at(j), at(j + 1)];
                const l = Math.hypot(u - a, v - b);
                const [s, t] = [(u - a) / l, (v - b) / l];
                const off = d === 2 ? 4 : 0;
                const [m, n] = [u - 9 * s - off * t, v - 9 * t + off * s];
                return <path key={j} d={`M${a + 9 * s - off * t} ${b + 9 * t + off * s}L${m} ${n}m${-6 * s - 4 * t} ${-6 * t + 4 * s}L${m} ${n}l${-6 * s + 4 * t} ${-6 * t - 4 * s}`} className="btw__arrow" />;
              })}
              {Array.from({ length: d }, (_, j) => <circle key={j} cx={at(j)[0]} cy={at(j)[1]} r={6} className="btw__root" />)}
            </g>
          );
        })}
      </svg>
      <div aria-live="polite">
        <p className="big">{!now ? "Some roots coincide modulo this prime. The theorem needs different roots, so it does not give the cycles here." : now.length === 1 ? "The polynomial is irreducible." : <>Factors of the degrees {say(now)}.</>}</p>
        <p>
          {now && (now[0] === 1 ? "The symmetry that belongs to it is the identity. " : `A symmetry moves the ${f.length - 1} complex roots in cycles of these lengths. `)}
          Seen so far: {[...found].map(([d, q]) => `${d} (first for ${q})`).join(", ") || "nothing"}. The group has {group} elements.
        </p>
      </div>
    </>
  );
}
