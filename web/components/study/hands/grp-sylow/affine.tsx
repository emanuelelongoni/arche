"use client";

import { Choose, Scrub, kept } from "../kit";
import { count, listed } from "../grp-shared/board";
import { left, multiplied, power, roots } from "./numbers";
import "./affine.css";

const PAIRS = [
  { p: 3, q: 7, c: 2 },
  { p: 3, q: 5, c: 2 },
  { p: 2, q: 5, c: 4 },
  { p: 5, q: 11, c: 3 },
  { p: 3, q: 13, c: 2 },
];
const own = kept(PAIRS[0]);
const LOOK = ["var(--canopy)", "var(--other)", "var(--ink-3)", "var(--bark, #7d6b52)"];

function Circle({ q, c }: { q: number; c: number }) {
  const at = (i: number, r = 128) => [160 + r * Math.sin((2 * Math.PI * i) / q), 160 - r * Math.cos((2 * Math.PI * i) / q)].map((x) => Math.round(x * 10) / 10);
  const cycles = multiplied(c, q);
  return (
    <svg viewBox="0 0 320 320" className="art affine" role="img" aria-label={`Multiplication by ${c} modulo ${q}: ${cycles.filter((x) => x.length > 1).map((x) => [...x, x[0]].join(" to ")).join("; ") || "nothing moves"}`}>
      <defs>
        {LOOK.map((fill, i) => (
          <marker key={i} id={`affine-${i}`} viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
            <path d="M0 0L10 5L0 10z" style={{ fill, stroke: "none" }} />
          </marker>
        ))}
      </defs>
      {cycles.flatMap((cycle, k) =>
        cycle.length < 2
          ? []
          : cycle.map((x, i) => {
              const [[a, b], [u, v]] = [at(x), at(cycle[(i + 1) % cycle.length])];
              const long = Math.hypot(u - a, v - b);
              const [dx, dy] = [(u - a) / long, (v - b) / long];
              // A little to the side, so that two arrows between the same points can be told apart.
              const p = (s: number, side: number) => `${Math.round(a + s * dx - side * dy)} ${Math.round(b + s * dy + side * dx)}`;
              return <path key={x} d={`M${p(17, 4)}Q${p(long / 2, 15)} ${p(long - 18, 4)}`} style={{ stroke: LOOK[k % 4] }} markerEnd={`url(#affine-${k % 4})`} />;
            }),
      )}
      {Array.from({ length: q }, (_, i) => {
        const [x, y] = at(i);
        const k = cycles.findIndex((z) => z.includes(i));
        return (
          <g key={i}>
            <circle cx={x} cy={y} r={15} style={{ fill: "var(--air)", stroke: i ? LOOK[k % 4] : "var(--ink)" }} />
            <text x={x} y={y}>
              {i}
            </text>
          </g>
        );
      })}
    </svg>
  );
}

/** A multiplier modulo q, and the group that it makes together with the shifts; or what the rules of two letters leave. */
export default function Affine({ show = "maps" }: { show?: "maps" | "rules" }) {
  const { p, q, c } = own.use();
  const good = roots(p, q);
  const r = power(c, p, q);
  const n = left(p, q, c);
  const chain = Array.from({ length: p + 1 }, (_, i) => power(c, i, q));
  const ord = multiplied(c, q)[0].length;
  return (
    <>
      <p>{show === "maps" ? "Choose two primes, and then a number c. The arrows go from x to cx." : "Your two primes and your number once more. Now it stands in the third rule."}</p>
      <Choose names={PAIRS.map((x) => `${x.p} and ${x.q}`)} at={PAIRS.findIndex((x) => x.p === p && x.q === q)} on={(i) => own.set(PAIRS[i])} label="The two primes" />
      <div className="duo">
        {show === "maps" ? (
          <Circle q={q} c={c} />
        ) : (
          <p className="big">
            a<sup>{q}</sup> = e,
            <br />b<sup>{p}</sup> = e,
            <br />
            bab<sup>−1</sup> = a
            <sup>
              <Scrub value={c} min={1} max={q - 1} px={22} label="The exponent s" on={(v) => own.set({ c: v })} />
            </sup>
          </p>
        )}
        <div className="duo__say" aria-live="polite" style={{ "--say": "13.5em" } as React.CSSProperties}>
          {show === "maps" ? (
            <>
              <p className="big">
                x ↦ <Scrub value={c} min={1} max={q - 1} px={22} label="The number c" on={(v) => own.set({ c: v })} /> x, modulo {q}
              </p>
              <p>
                {c === 1 ? "Nothing moves, and together with the shifts x ↦ x + d there is only the cyclic group of " + q + " shifts." : r === 1 ? `After ${p} steps everything is back. With the ${q} shifts this makes a group of ${p} · ${q} = ${p * q} maps x ↦ cx + d. It is not abelian, and it has ${q} subgroups of order ${p}, one for each point.` : `It takes ${ord} steps until everything is back, and not ${p}. With the shifts this makes a group of ${ord} · ${q} = ${ord * q} maps, and not of ${p * q}.`}
              </p>
              <p>
                {good.length > 1
                  ? `For ${p} steps the numbers ${listed(good.slice(1))} will do. ${good.length === 2 ? "" : "Each is a power of each other one, so they all give the same group."}`
                  : `No c other than 1 is back after ${p} steps: ${p} does not divide ${q - 1}. So here no group of ${p * q} maps is to be had, and every group with ${p * q} elements is cyclic.`}
              </p>
            </>
          ) : (
            <>
              <p className="big">{count(n, "element")} are left.</p>
              <p>
                Conjugate a by b, {p} times. The exponents are {chain.join(" → ")}. {r === 1 ? `The last one is 1, as b${p === 2 ? "²" : p === 3 ? "³" : "⁵"} = e demands.` : `But b${p === 2 ? "²" : p === 3 ? "³" : "⁵"} = e, so the last one should be 1. Hence a = a${[...String(r)].map((d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[+d]).join("")}, and with the first rule a = e.`}
              </p>
              <p>{r !== 1 ? "The rules have made one letter disappear. Only the powers of b remain." : c === 1 ? "Here a and b commute, and the group is cyclic." : `This is the group of maps, with x ↦ x + 1 for a and x ↦ ${c}x for b.`}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
