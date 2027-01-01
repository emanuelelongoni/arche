"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { and, minus } from "../ring-quotient/integers";
import { basis, degree, through, valueOf, type Frac, type Spot } from "./curve";
import "./through.css";

const GIVEN: { name: string; s: Spot[] }[] = [
  { name: "the values 2, 5, 4", s: [{ x: 1, y: 2 }, { x: 2, y: 5 }, { x: 3, y: 4 }] },
  { name: "only one is not 0", s: [{ x: 1, y: 0 }, { x: 3, y: 4 }, { x: 5, y: 0 }] },
  { name: "on a line", s: [{ x: 0, y: 1 }, { x: 2, y: 2 }, { x: 6, y: 4 }] },
  { name: "two at one place", s: [{ x: 1, y: 2 }, { x: 4, y: 5 }, { x: 4, y: 1 }] },
];
const [U, X0, Y0] = [66, 90, 330];
const px = (x: number) => X0 + x * U;
const py = (y: number) => Y0 - y * 46;
const UP = ["", "x", "x²"];
const word = (p: Frac[]) => {
  const t = p.map(([n, d], i) => ({ n, d, i })).filter((k) => k.n).reverse();
  return t.length ? t.map(({ n, d, i }, j) => `${j ? (n < 0 ? " − " : " + ") : n < 0 ? "−" : ""}${Math.abs(n) === d && i ? "" : d === 1 ? Math.abs(n) : `${Math.abs(n)}/${d}${i ? " " : ""}`}${UP[i]}`).join("") : "0";
};
const curve = (p: Frac[]) =>
  Array.from({ length: 141 }, (_, k) => k / 20 - 0.5)
    .map((x) => `${px(x).toFixed(1)} ${clamp(py(valueOf(p, x)), -4000, 4000).toFixed(1)}`)
    .join("L");

/** Three points that can be pulled: the polynomial through them, and the three polynomials it is made of. */
export default function Through() {
  const [s, set] = useState(GIVEN[0].s);
  const [pieces, setPieces] = useState(false);
  const svg = useRef<SVGSVGElement>(null);
  const put = (i: number, x: number, y: number) => set(s.map((p, j) => (j === i ? { x: clamp(Math.round(x), 0, 6), y: clamp(Math.round(y), -1, 6) } : p)));
  // Places that are taken twice: with one value they are one condition, with two values nothing can meet both.
  const once = s.filter((p, i) => s.findIndex((q) => q.x === p.x && q.y === p.y) === i);
  const clash = once.find((p, i) => once.some((q, j) => j > i && q.x === p.x));
  const ok = !clash;
  const p = ok ? through(once) : [];
  const deg = degree(p);
  const xs = once.map((q) => q.x);
  return (
    <>
      <p>Pull the points, also sideways. Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => JSON.stringify(g.s) === JSON.stringify(s))} on={(i) => set(GIVEN[i].s)} label="Three points to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 560 400" className="art art--square points" role="group" aria-label={`Points ${s.map((q) => `(${q.x}, ${q.y})`).join(", ")}`}>
          <defs>
            <clipPath id="points-window">
              <rect x={40} y={10} width={500} height={372} />
            </clipPath>
          </defs>
          <path d={`M40 ${Y0}H540`} className="axis" />
          {[0, 1, 2, 3, 4, 5, 6].map((x) => (
            <text key={x} x={px(x)} y={Y0 + 24} className="num--pale">
              {x}
            </text>
          ))}
          <g clipPath="url(#points-window)">
            {ok && pieces && once.map((q, i) => q.y !== 0 && <path key={i} d={`M${curve(basis(xs, i).map(([n, d]) => [n * q.y, d]))}`} className="hop hop-b" />)}
            {ok && <path d={`M${curve(p)}`} className="points__curve" />}
            {clash && <path d={`M${px(clash.x)} 10V382`} className="goal" strokeDasharray="7 6" />}
          </g>
          {s.map((q, i) => (
            <Grip key={i} svg={svg} x={px(q.x)} y={py(q.y)} now={q.y} min={-1} max={6} says={`the value ${q.y} at ${q.x}`} kind="a" label={`Point ${i + 1}`} move={(x, y) => put(i, (x - X0) / U, (Y0 - y) / 46)} nudge={(d, up) => put(i, q.x + (up ? 0 : d), q.y + (up ? d : 0))} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            {clash ? (
              "No polynomial goes through these points."
            ) : (
              <>
                <i>p</i> = {word(p)}
              </>
            )}
          </p>
          {clash ? (
            <p>
              At {clash.x} it would need two values. The moduli are x − {clash.x} twice, and these are not coprime: no combination of them is 1.
            </p>
          ) : (
            <>
              <p>
                {once.length < 3
                  ? `Two of the points are the same. So there ${once.length === 1 ? "is one condition" : "are two conditions"}, and degree less than ${once.length} is enough.`
                  : deg === 2
                    ? "This is the only one with degree less than 3."
                    : `The degree is less than 3, as promised. Here it is even ${deg < 0 ? "the polynomial 0" : deg}, and no other polynomial of degree less than 3 goes through the points.`}
              </p>
              <p>
                It is {once.map((q, i) => `${minus(q.y)} · L${"₁₂₃"[i]}`).join(" + ")}
                {once.length > 1 ? `, where each L is 1 at one of the places ${and(xs)} and 0 at the ${once.length > 2 ? "others" : "other"}` : ""}.
              </p>
            </>
          )}
        </div>
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" aria-pressed={pieces} onClick={() => setPieces(!pieces)}>
          {pieces ? "Hide the pieces" : "Show the pieces it is made of"}
        </button>
      </p>
    </>
  );
}
