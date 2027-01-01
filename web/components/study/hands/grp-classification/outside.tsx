"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Up } from "../grp-permutations/draw";
import { gcd, round, upTo } from "../grp-permutations/perm";
import { modulo } from "./orders";
import { Raised } from "./raised";
import { counted, nameOf, turned } from "./small";
import "./classification.css";

const name = (n: number, r: number, s: number) => {
  const is = nameOf(turned(n, 2, r, s))!;
  return /[KQ]/.test(is) && n === 8 ? "A group with sixteen elements." : `This is ${is}.`;
};

const OUTSIDE = 28;
const POWERS = 182;

/** The group that a and b generate if b conjugates a to a power of a and b² is a power of a: the powers of a, the other coset, and where its squares lie. */
export default function Outside() {
  const [{ n, r, s }, set] = useState({ n: 6, r: 5, s: 3 });
  const units = upTo(n).filter((k) => gcd(k, n) === 1);
  const good = (r * r) % n === 1 && (r * s) % n === s;
  // (aⁱb)² = aⁱ · a^{ri} · b²
  const squares = upTo(n).map((i) => modulo(i + r * i + s, n));
  const c = good ? counted(turned(n, 2, r, s)) : null;
  // Two rows, so that a straight line from the upper to the lower one meets no element but its own two.
  const at = (i: number, y: number) => [round(200 + 48 * (i - (n - 1) / 2)), y];
  const power = (i: number, b = false) => (
    <>
      {i ? "a" : b ? "" : "e"}
      {i > 1 && (
        <tspan dy="-5" fontSize="10">
          {i}
        </tspan>
      )}
      {b && <tspan dy={i > 1 ? 5 : 0}>b</tspan>}
    </>
  );
  const A = ({ k }: { k: number }) => (k ? <>a{k > 1 && <Up>{k}</Up>}</> : <>e</>);
  const hit = [...new Set(squares)].sort((x, y) => x - y);
  return (
    <>
      <p>
        a has order <Scrub value={n} min={3} max={8} px={26} label="The order of a" on={(v) => set({ n: v, r: v - 1, s: v % 2 ? 0 : v / 2 })} />, b lies outside its powers, and a and b generate the group. Let bab<Up>−1</Up> = <Scrub value={units.indexOf(r)} min={0} max={units.length - 1} px={30} label="What b makes of a" show={(i) => <A k={units[i]} />} on={(i) => set({ n, r: units[i], s })} /> and b<Up>2</Up> = <Scrub value={s} min={0} max={n - 1} px={26} label="The square of b" show={(i) => <A k={i} />} on={(v) => set({ n, r, s: v })} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 400 210" className="art art--square rings" role="img" aria-label={good ? "Above the elements outside, below the powers of a, and a line from each element outside to its square" : "Above the elements outside, below the powers of a, without lines, since there is no such group"}>
          {good && squares.map((q, i) => {
            const [[x, y], [u, v]] = [at(i, OUTSIDE), at(q, POWERS)];
            return <path key={i} className="squareway" d={`M${x} ${y}L${u} ${v}`} />;
          })}
          {[OUTSIDE, POWERS].map((row) => upTo(n).map((i) => (
            <g key={`${row} ${i}`} transform={`translate(${at(i, row).join(" ")})`}>
              <circle r={17} className={`spot ${good && row === POWERS && hit.includes(i) ? "is-minus" : ""}`} />
              <text y={5} className="small">
                {power(i, row === OUTSIDE)}
              </text>
            </g>
          )))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {good && c ? (
            <>
              <p className="big">{name(n, r, s)}</p>
              <p>{hit.length === 1 ? <>All {n} elements outside have the same square <A k={hit[0]} />. No other choice of b changes it.</> : <>The elements outside have {hit.length} different squares. {hit.includes(0) ? s ? "One of them is e, so one could have chosen b with b² = e." : "Some other choice of b has another square." : "None of them is e, so no choice of b has order 2."}</>}</p>
              <p>Elements of order 2: {c.orders.get(2) ?? 0}. Largest order: {Math.max(...c.orders.keys())}. {r === 1 ? "The group is commutative." : "The group is not commutative."}</p>
            </>
          ) : (
            <>
              <p className="big">There is no such group.</p>
              <p>
                {(r * r) % n !== 1 ? (
                  <>
                    To conjugate twice by b takes a to <A k={(r * r) % n} />. But b<Up>2</Up> is a power of a, and it leaves a alone.
                  </>
                ) : (
                  <>
                    b commutes with b<Up>2</Up> = <A k={s} />. But it would take <A k={s} /> to <A k={(r * s) % n} />.
                  </>
                )}
              </p>
              <p>
                {(r * r) % n === 1 ? <>With this rule for a, b<Up>2</Up> can be one of these powers of a: <Raised>{upTo(n).filter((k) => (r * k) % n === k).map((k) => (k > 1 ? `a^${k}` : k ? "a" : "e")).join(", ")}</Raised>.</> : <>With this rule for a, no power of a can be b<Up>2</Up>.</>}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
