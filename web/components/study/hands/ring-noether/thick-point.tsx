"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub, signed } from "../kit";
import { membership, zeros } from "./ideals";
import "./noether.css";

const START: Record<string, number[]> = { "xy + x²": [0, 0, 0, 1, 1, 0], "y + x": [0, 1, 1, 0, 0, 0], x: [0, 1, 0, 0, 0, 0] };
const TERMS = ["", "x", "y", "x²", "xy", "y²"];
const N = 210;

/** A polynomial, an arrow that leaves the line x = 0 at the origin, and which of the three ideals contain the polynomial. */
export default function ThickPoint() {
  const [f, set] = useState(START["xy + x²"]);
  const [c, turn] = useState(-2);
  const has = membership(f, c);
  const names = Object.keys(START);
  const long = 120 / Math.hypot(1, c);
  const [u, v] = [210 + long, 210 + c * long];
  const q = c < 0 ? `y − ${c === -1 ? "" : -c}x` : c ? `y + ${c === 1 ? "" : c}x` : "y";
  const says = (yes: boolean) => (yes ? "yes" : "no");
  return (
    <>
      <Choose names={names} at={names.findIndex((n) => START[n].join() === f.join())} on={(i) => set(START[names[i]])} label="Examples" />
      <div className="duo">
        <svg viewBox="0 0 420 420" className="art art--square" role="img" aria-label={`The line x = 0, the zeros of the polynomial, and an arrow at the origin with the slope ${signed(-c)}`}>
          <path className="rn-line" d="M210 0V420" />
          <path className="rn-axis" d="M0 210H420" />
          <path className="rn-zero" d={zeros(f, 2, N, 0.03).map(([x, y, l]) => `M${2 * x} ${2 * y}h${2 * l}v2h${-2 * l}z`).join("")} />
          <path className="rn-arrow" d={`M210 210L${u} ${v}M${u - (14 * (1 - c * 0.6)) / Math.hypot(1, c)} ${v - (14 * (c + 0.6)) / Math.hypot(1, c)}L${u} ${v}L${u - (14 * (1 + c * 0.6)) / Math.hypot(1, c)} ${v - (14 * (c - 0.6)) / Math.hypot(1, c)}`} />
        </svg>
        <div>
          <p className="rn-eq">
            <i>f</i> ={" "}
            {TERMS.map((t, i) => (
              <span key={i}>
                <Scrub value={f[i]} min={-3} max={3} label={i ? `The coefficient of ${t}` : "The constant term"} show={(n) => (n < 0 ? `(−${-n})` : n)} on={(n) => set(f.map((w, j) => (j === i ? n : w)))} />
                <i>{t}</i>
                {i < 5 && " + "}
              </span>
            ))}
          </p>
          <p className="rn-eq">
            <i>c</i> = <Scrub value={c} min={-3} max={3} label="c, which turns the arrow" on={turn} />
          </p>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
            <p>
              Is f in (x), so 0 on the line? {says(has.line)}.
              <br />
              Is f in (x², {q}), so 0 at the origin and at first without growth along the arrow? {says(has.point)}.
              <br />
              Is f in (x², xy)? {says(has.both)}.
            </p>
            <p className="big">{has.line && has.point ? "In both, and so in I. Turn the arrow: nothing changes." : has.point ? "The arrow says yes, the line says no." : has.line ? "The line says yes, the arrow says no, wherever it points." : "In neither."}</p>
          </div>
        </div>
      </div>
      <p className="rn-under">Here the numbers are real. The dark shading shows the real zeros of f approximately. The light band is the line x = 0.</p>
    </>
  );
}
