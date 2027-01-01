"use client";

import { useState } from "react";
import { Scrub, signed } from "../kit";
import "./draw.css";

const word = (a: number, b: number) => (b === 0 ? signed(a) : `${a ? `${signed(a)} ${b < 0 ? "−" : "+"} ` : b < 0 ? "−" : ""}${Math.abs(b) === 1 ? "" : Math.abs(b)}√2`);

function Picture({ x, u, name }: { x: number; u: number; name: string }) {
  const c = 85;
  const h = 1 - x * x;
  return (
    <figure className="drw__twin">
      <svg viewBox="0 0 170 150" role="img" aria-label={`The line stands at ${x.toFixed(3)} and ${h > 0 ? "meets" : h === 0 ? "touches" : "misses"} the circle`}>
        <path d={`M0 75H170M${c} 0V150`} className="axis" />
        <circle cx={c} cy={75} r={u} className="drw__circle" />
        <path d={`M${(c + u * x).toFixed(1)} 6V144`} className="drw__crease" />
        {h >= 0 && [1, -1].map((s) => <circle key={s} cx={(c + u * x).toFixed(1)} cy={(75 - s * u * Math.sqrt(h)).toFixed(1)} r={4.5} className="drw__root" />)}
      </svg>
      <figcaption>
        x = {name}{Number.isInteger(x) ? "" : ` ≈ ${x.toFixed(3).replace("-", "−")}`}
      </figcaption>
    </figure>
  );
}

/** One line and its twin: the same drawing with −√2 in the place of √2. */
export default function Twins() {
  const [a, setA] = useState(-1);
  const [b, setB] = useState(1);
  const [x, y] = [a + b * Math.SQRT2, a - b * Math.SQRT2];
  const [m, n] = [x * x < 1, y * y < 1];
  const rational = b === 0;
  // One scale for both pictures, small enough for the line that is farther away.
  const u = Math.min(27, 82 / Math.max(1, Math.abs(x), Math.abs(y)));
  return (
    <>
      <p>
        A vertical line at <Scrub value={a} min={-3} max={3} label="The rational part" on={setA} /> + <Scrub value={b} min={-2} max={2} label="The factor of the square root" on={setB} /> · √2, and the unit circle.
      </p>
      <div className="drw__pair">
        <Picture x={x} u={u} name={word(a, b)} />
        <Picture x={y} u={u} name={word(a, -b)} />
      </div>
      <div aria-live="polite">
        <p className="big">{m && n ? "Both lines meet the circle." : m || n ? "Only one of the two lines meets the circle." : rational && Math.abs(a) === 1 ? "The line touches the circle." : "Neither line meets the circle."}</p>
        <p>
          {rational
            ? "Without √2 both pictures are the same."
            : m && n
              ? "So the heights are real in both pictures."
              : m
                ? "The heights in the left picture are real. In the right one they would be square roots of a negative number. So a stick cannot find the points on the left."
                : n
                  ? "Now the points are on the right. The two pictures have changed their roles."
                  : "There is nothing to find in either picture."}
        </p>
      </div>
    </>
  );
}
