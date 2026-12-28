"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { unit, type Vec } from "../lin-svd/plane";
import { turned } from "./calc";

const [CX, CY, R] = [230, 190, 165];
const across = (deg: number, r = R) => {
  const [x, y]: Vec = unit(45 + deg);
  return `M${(CX - r * x).toFixed(1)} ${(CY + r * y).toFixed(1)}L${(CX + r * x).toFixed(1)} ${(CY - r * y).toFixed(1)}`;
};
const [L0, LU] = [50, 72];
/** The angle between two lines, from 0 to 90 degrees. */
const apart = (a: number, b: number) => Math.abs(((((a - b) % 180) + 270) % 180) - 90);

/** Solving again and again with A - mu I, where A has the rows (2, 1) and (1, 2): the reader takes the guess mu and the first vector. */
export default function OwnGuess() {
  const [mu, setMu] = useState(0.4);
  const [from, setFrom] = useState(20);
  const [line, field] = [useRef<SVGSVGElement>(null), useRef<SVGSVGElement>(null)];
  const none = mu === 1 || mu === 3;
  const lines = [from];
  if (!none) for (let k = 0; k < 6; k++) lines.push(turned(lines[k], mu));
  const goal = mu < 2 ? 90 : 0;
  const q = mu < 2 ? Math.abs((1 - mu) / (3 - mu)) : Math.abs((3 - mu) / (1 - mu));
  const [stuck, there] = [apart(from, goal) > 89.99, apart(from, goal) < 0.01];
  const name = mu < 2 ? "(1, −1)" : "(1, 1)";
  const setAngle = (d: number) => {
    const near = Math.round(d / 90) * 90;
    setFrom((((Math.abs(d - near) < 2 ? near : Math.round(d)) % 180) + 180) % 180);
  };
  return (
    <>
      <p>
        Take <i>A</i> with the rows (2, 1) and (1, 2). It has the eigenvalue 3 on the line of (1, 1), and 1 on the line of (1, −1). Pull your guess μ, and turn the first vector.
      </p>
      <svg ref={line} viewBox="0 0 460 92" className="art art--square" style={{ maxWidth: 620 }} role="group" aria-label="The guess on the line of numbers">
        <path className="axis" d={`M10 40H450`} />
        {[-0, 1, 2, 3, 4, 5].map((v) => (
          <g key={v}>
            <path className="axis" d={`M${L0 + v * LU} 34V46`} />
            <text x={L0 + v * LU} y={74} className={v === 1 || v === 3 ? "num--goal" : undefined}>
              {v}
            </text>
          </g>
        ))}
        {[1, 3].map((v) => (
          <circle key={v} cx={L0 + v * LU} cy={40} r={6} style={{ fill: "var(--ink)" }} />
        ))}
        <Grip svg={line} x={L0 + mu * LU} y={40} now={mu} min={-0.5} max={5.5} kind="b" label="The guess" move={(x) => setMu(clamp(Math.round(((x - L0) / LU) * 20) / 20, -0.5, 5.5))} nudge={(d) => setMu(clamp(Math.round((mu + d / 20) * 20) / 20, -0.5, 5.5))} />
      </svg>
      <div className="duo">
        <svg ref={field} viewBox="0 0 460 380" className="art art--square" role="group" aria-label="The lines after each step">
          {[0, 90].map((d) => (
            <path key={d} className="guide" d={across(d, 182)} />
          ))}
          {lines.slice(1).map((d, i) => (
            <path key={i} className="hop hop-b" d={across(d)} style={{ strokeWidth: 4, opacity: 0.25 + 0.13 * i }} />
          ))}
          <path className="hop hop-a" d={across(from)} style={{ strokeWidth: 3 }} />
          <Grip svg={field} x={CX + unit(45 + from)[0] * R} y={CY - unit(45 + from)[1] * R} now={from} min={0} max={179} says={`${from} degrees from the line of (1, 1)`} kind="a" label="The first vector" move={(x, y) => setAngle((Math.atan2(CY - y, x - CX) * 180) / Math.PI - 45)} nudge={(d) => setAngle(from + d * 3)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">
            {none ? "There is no unique solution." : mu === 2 ? (stuck || there ? "It stays where it is." : "The line swings and does not settle.") : stuck ? "It stays where it is." : there ? "It is there already." : `The lines turn to ${name}.`}
          </p>
          <p>
            {none
              ? `You have guessed the eigenvalue ${mu} exactly, and A − μI has no inverse: a system has no solution or infinitely many. Move a hair to the side, and the guess is as good as one can wish.`
              : mu === 2
                ? stuck || there
                  ? "This vector is an eigenvector, so its line stays. All other lines swing between two places, for 2 is equally far from both eigenvalues."
                  : "Your guess is equally far from both eigenvalues. Neither of them wins."
                : stuck
                  ? `Your guess calls for the line of ${name}, but the first vector has no part in that direction. Turn it a little.`
                  : `${mu < 2 ? "1" : "3"} is the eigenvalue nearest to your guess. In each step the wrong part becomes ${dec(1 / q, 1 / q >= 20 ? 0 : 1)} times smaller, beside the right one.`}
          </p>
          {!none && !stuck && !there && mu !== 2 && <p>After six steps the angle that is left is {apart(lines[6], goal) < 0.01 ? "less than a hundredth of a degree" : `${dec(apart(lines[6], goal), apart(lines[6], goal) < 1 ? 2 : 0)}°`}.</p>}
        </div>
      </div>
    </>
  );
}
