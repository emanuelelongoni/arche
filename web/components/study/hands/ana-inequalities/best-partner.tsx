"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { best, bill, fits, partner, size } from "./products";
import "./inequalities.css";

const LISTS = [[3, 2], [4, 1], [2, 2]];
const [L, FLOOR, ONE] = [46, 330, 262];
const X = (x: number) => L + x * ONE;
const Y = (y: number) => FLOOR - y * ONE;

/** A list with two entries and its partners of size 1. The sum of the products is largest where a level line touches the curve. */
export default function BestPartner() {
  const [k, setK] = useState(0);
  const [p, setP] = useState(2);
  const [t, setT] = useState(0.85);
  const svg = useRef<SVGSVGElement>(null);
  const a = LISTS[k];
  const q = fits(p);
  const b = partner(t, q);
  const [sum, bound] = [bill(a, b), size(a, p)];
  const c = best(a, p);
  const near = Math.max(Math.abs(b[0] - c[0]), Math.abs(b[1] - c[1])) < 0.02;
  const put = (v: number) => setT(clamp(Math.round(v * 200) / 200, 0, 1));
  const curve = Array.from({ length: 101 }, (_, i) => partner(i / 100, q).map((v, j) => (j ? Y(v) : X(v)).toFixed(1)).join(" "));
  // The level line a₁x + a₂y = sum, cut off at the edges of the drawing.
  const [right, top] = [1.45, 1.18];
  const ends = [
    [sum / a[0] <= right ? sum / a[0] : right, sum / a[0] <= right ? 0 : (sum - a[0] * right) / a[1]],
    [sum / a[1] <= top ? 0 : (sum - a[1] * top) / a[0], sum / a[1] <= top ? sum / a[1] : top],
  ];
  return (
    <>
      <Choose names={LISTS.map((l) => `a = (${l.join(", ")})`)} at={k} on={setK} label="The list a" />
      <p>
        The exponent for <i>a</i> is <i>p</i> = <Scrub value={p} min={1.25} max={8} step={0.25} px={12} label="The exponent p" show={(v) => String(v)} on={setP} />, and so <i>q</i> = <i>p</i>/(<i>p</i> − 1) {Number.isInteger(q * 1000) ? "=" : "≈"} {String(Number(q.toFixed(3)))}. Pull <i>b</i> along the curve.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 370" className="art art--square" role="group" aria-label={`The partners of size 1 for the exponent ${dec(q)}, with the chosen one at ${dec(b[0])}, ${dec(b[1])}`}>
          <path className="axis" d={`M${L} ${Y(top)}V${FLOOR}H${X(right)}`} />
          <path className="ai-line" d={`M${curve.join("L")}`} />
          <path className="ai-other" d={`M${ends.map(([x, y]) => `${X(x).toFixed(1)} ${Y(y).toFixed(1)}`).join("L")}`} />
          <text x={X(1)} y={FLOOR + 26}>
            1
          </text>
          <text x={L - 16} y={Y(1) + 6}>
            1
          </text>
          <Grip
            svg={svg}
            x={Number(X(b[0]).toFixed(1))}
            y={Number(Y(b[1]).toFixed(1))}
            now={t}
            min={0}
            max={1}
            says={`${dec(b[0])} and ${dec(b[1])}`}
            kind="a"
            label="The partner b"
            move={(x, y) => put((Math.atan2(Math.max(0, FLOOR - y), Math.max(0, x - L)) * 2) / Math.PI)}
            nudge={(d, upright) => put(t + (upright ? d : -d) / 200)}
          />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p>
            <i>b</i> is about ({dec(b[0])}, {dec(b[1])}).
          </p>
          <p className="big">
            The sum <i>a</i>₁<i>b</i>₁ + <i>a</i>₂<i>b</i>₂ is about {dec(sum)}.
          </p>
          <p>
            The size of <i>a</i> is about {dec(bound)}. {near ? `The best partner is here, or very near. It is about (${dec(c[0])}, ${dec(c[1])}).` : "On the brown line the sum has everywhere the same value. A part of the curve lies beyond it, and there the partners are better."}
          </p>
        </div>
      </div>
    </>
  );
}
