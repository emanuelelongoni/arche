"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec, gcd } from "../numbers";
import { ABOVE, roots } from "./over";
import "./over.css";

const S = 100, T = 14, TOP = 8;
const near = (v: number, n: number) => `${Math.abs(Number(v.toFixed(n)) - v) < 1e-9 ? "=" : "≈"} ${dec(v, n)}`;
/** x = (k/12)³ as a fraction, with a decimal beside it if it has no short one. */
const exact = (k: number) => {
  const g = gcd(k ** 3, 1728), [p, q] = [k ** 3 / g, 1728 / g];
  return q === 1 ? dec(p, 0) : `${p < 0 ? "−" : ""}${Math.abs(p)}/${q} ${near(p / q, 4)}`;
};
/** The points of a curve over one x. Near 0 some of them leave the picture. */
export default function Runaway() {
  const [i, choose] = useState(1);
  const [k, move] = useState(-9);
  const x = (k / 12) ** 3;
  const ys = roots(ABOVE[i].eq(x)) ?? [];
  const real = ys.filter((r) => r.im === 0).map((r) => r.re);
  // Dots over many x and beside many y. Neighbouring dots run together.
  const dots: string[] = [];
  for (let n = -240; n <= 240; n++) {
    const u = n / 240;
    for (const r of (n && roots(ABOVE[i].eq(u))) || []) if (r.im === 0 && Math.abs(r.re) <= TOP) dots.push(`M${(u * S).toFixed(1)} ${(-r.re * T).toFixed(1)}h.01`);
  }
  for (let n = -400; n <= 400; n++) {
    const y = (n / 400) * TOP, u = n ? ABOVE[i].x(y) : 9;
    if (Math.abs(u) <= 1) dots.push(`M${(u * S).toFixed(1)} ${(-y * T).toFixed(1)}h.01`);
  }
  return (
    <>
      <Choose names={ABOVE.map((c) => c.name)} at={i} on={choose} label="The curve" />
      <div className="duo">
        <svg viewBox="-112 -122 224 244" className="ro" role="img" aria-label={`${ABOVE[i].name}, with the points over x = ${dec(x, 4)}`}>
          <path className="g" d="M-108 0H108M0 -118V118" />
          <path className="l" style={{ strokeLinecap: "round" }} d={dots.join("")} />
          <path className="o" d={`M${x * S} -118V118`} />
          {real.map((y, j) => (Math.abs(y) <= TOP ? <circle key={j} className="b" cx={x * S} cy={-y * T} r={5} /> : <path key={j} className="b" style={{ fill: "var(--other)" }} d={y > 0 ? `M${x * S - 7} -108h14l-7 -12z` : `M${x * S - 7} 108h14l-7 12z`} />))}
        </svg>
        <div className="duo__say">
          <p><i>x</i> = <Scrub value={k} min={-12} max={12} label="x" show={() => exact(k)} on={move} /></p>
          <div aria-live="polite">
            {real.length > 0 && <p>{real.map((y, j) => <span key={j}>{j > 0 && " and "}<i>y</i> {near(y, 2)}</span>)}</p>}
            {ys.length > real.length && <p>{real.length ? "" : "Two points that are not real."}</p>}
            {ys.length === 0 && <p className="big">There is no point.</p>}
            <p>Only real points are drawn. {real.some((y) => Math.abs(y) > TOP) ? "An arrow marks a point that has left the picture." : "Bring x nearer to 0, from both sides."}</p>
          </div>
        </div>
      </div>
    </>
  );
}
