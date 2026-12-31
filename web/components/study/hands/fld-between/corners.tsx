"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { crowds, images, lead, sum } from "./between";
import "./between.css";

const PRIMES = [5, 7, 11, 13];
const [C, R] = [110, 88];

/** The reader chooses corners of a regular polygon and sees how many images their sum has. */
export default function Corners() {
  const [i, setI] = useState(1);
  const [s, setS] = useState([1, 2, 4]);
  const p = PRIMES[i];
  const all = s.length ? images(p, s) : [[]];
  const n = all.length;
  const sums = all.map((t) => sum(p, t));
  const far = Math.max(1.4, ...sums.map(([x, y]) => Math.hypot(x, y)));
  const places = sums.map(([x, y]) => [C + (84 * x) / far, C - (84 * y) / far]);
  const close = crowds(places, C);
  const tap = (k: number) => setS(s.includes(k) ? s.filter((a) => a !== k) : [...s, k].sort((a, b) => a - b));
  const corner = (k: number) => [C + R * Math.cos((2 * Math.PI * k) / p), C - R * Math.sin((2 * Math.PI * k) / p)];
  const m = p % 4 === 1 ? (p - 1) / 4 : -(p + 1) / 4;
  return (
    <>
      <Choose names={PRIMES.map((k) => `${k} corners`)} at={i} on={(k) => (setI(k), setS([1]))} label="The number of corners" />
      <p>Tap corners to add them. The corner 0 is the number 1 and stays out.</p>
      <div className="duo">
        <svg viewBox="0 0 220 220" className="art" role="group" aria-label="The corners">
          <path d={"M" + Array.from({ length: p }, (_, k) => corner(k).map((v) => v.toFixed(1)).join(" ")).join("L") + "Z"} className="btw__line" />
          {Array.from({ length: p }, (_, k) => {
            const [x, y] = corner(k);
            return k === 0 ? (
              <circle key={k} cx={x} cy={y} r={4} className="btw__open" />
            ) : (
              <g key={k} className="btw__tap" role="button" tabIndex={0} aria-pressed={s.includes(k)} aria-label={`Corner ${k}`} onClick={() => tap(k)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), tap(k))}>
                <circle cx={x.toFixed(1)} cy={y.toFixed(1)} r={13} className={s.includes(k) ? "btw__node btw__node--on" : "btw__node"} />
                <text x={x.toFixed(1)} y={(y + 5).toFixed(1)} className={s.includes(k) ? "btw__name btw__name--on" : "btw__name"}>{k}</text>
              </g>
            );
          })}
        </svg>
        <svg viewBox="0 0 220 220" className="art" role="img" aria-label={`The sum has ${n} different image${n === 1 ? "" : "s"}${close.length ? `, and some of them lie close together: ${close.map((b) => b.n).join(", ")}` : ""}`}>
          <path d="M110 10V210M10 110H210" className="btw__axis" />
          {places.map(([x, y], k) => <circle key={k} cx={x.toFixed(1)} cy={y.toFixed(1)} r={k ? 5 : 7} className={k ? "btw__open" : "btw__root"} />).reverse()}
          {close.map((b, k) => (
            <g key={k}>
              <path d={lead(b)} className="btw__lead" />
              <text x={b.x.toFixed(1)} y={(b.y + 4.5).toFixed(1)} className="btw__no">{b.n}</text>
            </g>
          ))}
        </svg>
      </div>
      <div aria-live="polite">
        <p className="big">
          {s.length ? `The sum has ${n} ${n === 1 ? "image" : "different images"}, so the degree ${n}.` : "Nothing is chosen, and the sum is 0."}
        </p>
        {close.length > 0 && <p>Each small number says how many different images lie close together at the other end of its line.</p>}
        <p>
          {n > 1 && (n < 7 || close.length > 0) ? `The sets are ${all.map((t) => `{${t.join(", ")}}`).join(", ")}. ` : ""}
          {n === 2 && <>The two sums are the roots of X² + X {m > 0 ? "−" : "+"} {Math.abs(m)}, so they are (−1 ± √{p % 4 === 1 ? p : `−${p}`})/2.</>}
          {n === 1 && s.length > 0 && "All corners except the corner 0 have the sum −1."}
        </p>
      </div>
    </>
  );
}
