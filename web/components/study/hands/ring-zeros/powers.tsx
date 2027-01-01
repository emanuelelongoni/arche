"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { firstPower, IDEALS, inside, monomial, up } from "./zeros";
import "./zeros.css";

const N = 9, S = 24;
/** The monomials in an ideal, and the powers of one of them. */
export default function Powers() {
  const [i, choose] = useState(0);
  const [[a, b], put] = useState([1, 1]);
  const [shown, step] = useState(1);
  const J = IDEALS[i], k = firstPower(J.gens, a, b);
  const at = (x: number, y: number) => [16 + S * x + S / 2, S * (N - 1 - y) + S / 2];
  const move = (x: number, y: number) => (put([x, y]), step(1));
  const path = Array.from({ length: shown }, (_, n) => [a * (n + 1), b * (n + 1)]).filter(([x, y]) => x < N && y < N);
  const arrived = inside(J.gens, a * shown, b * shown);
  return (
    <>
      <Choose names={IDEALS.map((j) => j.name)} at={i} on={(j) => (choose(j), step(1))} label="The generators of the ideal" />
      <div className="duo">
        <svg viewBox={`0 0 ${16 + S * N} ${S * N + 16}`} className="rz" style={{ maxWidth: 360 }} role="img" aria-label={`The monomials in the ideal of ${J.name}, and powers of ${monomial(a, b)}`}>
          {Array.from({ length: N * N }, (_, n) => {
            const x = n % N, y = Math.floor(n / N);
            return <rect key={n} data-in={inside(J.gens, x, y) ? "" : undefined} x={16 + S * x} y={S * (N - 1 - y)} width={S} height={S} />;
          })}
          {Array.from({ length: N }, (_, n) => <g key={n}><text x={at(n, 0)[0]} y={S * N + 13}>{n}</text><text x={7} y={at(0, n)[1] + 4}>{n}</text></g>)}
          <path className="step" d={`M${path.map(([x, y]) => at(x, y).join(" ")).join("L")}`} />
          {path.map(([x, y]) => <circle key={`${x},${y}`} className="b" cx={at(x, y)[0]} cy={at(x, y)[1]} r={5} />)}
        </svg>
        <div className="duo__say">
          <p>The box in column <i>i</i> and row <i>j</i> stands for <i>x</i><sup>i</sup><i>y</i><sup>j</sup>. The green ones lie in the ideal <i>J</i>. The zeros of <i>J</i> are {J.zeros}.</p>
          <p><i>f</i> = <i>x</i><sup><Scrub value={a} min={0} max={3} label="Exponent of x in f" on={(n) => (n || b) && move(n, b)} /></sup> <i>y</i><sup><Scrub value={b} min={0} max={3} label="Exponent of y in f" on={(n) => (n || a) && move(a, n)} /></sup></p>
          <div aria-live="polite">
            <p className="big">{arrived ? `f${up(shown)} lies in J.` : shown === 1 ? "f does not lie in J." : `f${up(shown)} does not lie in J.`}</p>
            {!arrived && k > 0 && <button type="button" className="btn" onClick={() => step(shown + 1)}>The next power</button>}
            {!k && <p>No power of <i>f</i> lies in <i>J</i>. At which zero of <i>J</i> is <i>f</i> not 0?</p>}
          </div>
        </div>
      </div>
    </>
  );
}
