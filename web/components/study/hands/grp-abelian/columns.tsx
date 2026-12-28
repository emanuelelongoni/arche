"use client";

import { useMemo, useState, type CSSProperties } from "react";
import { Choose, Scrub } from "../kit";
import { exponent, order, power, trade, units } from "./abelian";
import "./grp-abelian.css";

const FLOOR = 216;

/** An order as columns, one for each prime, as high as the prime occurs. What is not kept is only an outline. */
function Columns({ x, head, block, rows }: { x: number; head: string; block: number; rows: { p: number; high: number; kept: boolean }[] }) {
  const step = Math.min(46, 150 / rows.length);
  return (
    <g transform={`translate(${x} 0)`}>
      <text y={FLOOR + 66} className="cap">
        {head}
      </text>
      <path d={`M-84 ${FLOOR}H84`} className="axis" />
      {rows.map(({ p, high, kept }, i) => {
        const at = (i - (rows.length - 1) / 2) * step;
        return (
          <g key={p}>
            {Array.from({ length: high }, (_, k) => (
              <rect key={k} x={at - 14} y={FLOOR - 4 - (k + 1) * block} width={28} height={block - 3} rx={4} className={kept ? "bar" : "ab-given"} />
            ))}
            <text x={at} y={FLOOR + 28}>
              {p}
            </text>
          </g>
        );
      })}
    </g>
  );
}

const Pow = ({ a, k }: { a: number; k: number }) => (
  <>
    {a}
    {k > 1 && <sup>{k}</sup>}
  </>
);

/** Two elements of the units modulo n, their orders prime by prime, and the element that keeps the higher column everywhere. */
export default function TwoOrders() {
  const [{ n, a, b }, set] = useState({ n: 241, a: 2, b: 5 });
  const { all, best } = useMemo(() => ({ all: units(n), best: exponent(n) }), [n]);
  const [p, q, plain] = [order(a, n), order(b, n), order((a * b) % n, n)];
  const { rows, k, l } = trade(p, q);
  const c = (power(a, k, n) * power(b, l, n)) % n;
  const made = order(c, n);
  const block = Math.min(46, 200 / Math.max(1, ...rows.map((r) => Math.max(r.i, r.j))));
  const put = (m: number) => {
    const u = units(m);
    const near = (v: number) => u.reduce((x, y) => (Math.abs(y - v) < Math.abs(x - v) ? y : x), u[0]);
    set({ n: m, a: near(a), b: near(b) });
  };
  const pick = (label: string, v: number, on: (v: number) => void) => <Scrub value={all.indexOf(v)} min={0} max={all.length - 1} px={12} label={label} show={(i) => String(all[i])} on={(i) => on(all[i])} />;
  return (
    <>
      <p>
        Modulo <Scrub value={n} min={3} max={1000} px={5} label="The modulus" on={put} /> take <i>a</i> = {pick("The element a", a, (v) => set({ n, a: v, b }))} and <i>b</i> = {pick("The element b", b, (v) => set({ n, a, b: v }))}.
      </p>
      <div className="duo">
        <svg viewBox="0 0 600 292" className="art" role="img" aria-label={`The order of a is ${p}, the order of b is ${q}, and the element made from them has the order ${made}`}>
          <Columns x={100} block={block} head={`a: ${p}`} rows={rows.map((r) => ({ p: r.p, high: r.i, kept: r.i >= r.j }))} />
          <Columns x={300} block={block} head={`b: ${q}`} rows={rows.map((r) => ({ p: r.p, high: r.j, kept: r.j > r.i }))} />
          <Columns x={500} block={block} head={`c: ${made}`} rows={rows.map((r) => ({ p: r.p, high: Math.max(r.i, r.j), kept: true }))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12.5em" } as CSSProperties}>
          <p className="big">
            <i>a</i> has the order {p}, and <i>b</i> has the order {q}.
          </p>
          <p>
            Keeping the higher column at each prime gives <i>c</i> = <Pow a={a} k={k} /> · <Pow a={b} k={l} />, which is {c} modulo {n}. Its order is {made}.
            {plain !== made && (
              <>
                {" "}
                The product <i>ab</i> alone has only the order {plain}.
              </>
            )}
          </p>
          <p>
            {made === best ? (
              `No remainder does better: the exponent is ${best}.`
            ) : (
              <>
                The exponent of all {all.length} remainders is {best}. Another <i>b</i> would have a higher column.
              </>
            )}
          </p>
          <div className="hands__acts">
            <Choose names={["put c in the place of a"]} at={-1} on={() => set({ n, a: c, b })} label="Go on" />
          </div>
        </div>
      </div>
    </>
  );
}
