"use client";

import { useRef, useState } from "react";
import { Grip, Scrub } from "../kit";
import { clamp } from "../numbers";
import { Said, round } from "../ana-shared/plot";
import { image } from "./mass";

const [X, Y] = [(x: number) => 84 + 70 * x, (y: number) => 224 - 70 * y];
const [U, V] = [(u: number) => 284 + 64 * u, (v: number) => 224 - 64 * v];
const bent = (x: number, y: number) => `${round(U(Math.exp(x) * Math.cos(y)))} ${round(V(Math.exp(x) * Math.sin(y)))}`;
const way = (a: [number, number], b: [number, number]) => Array.from({ length: 25 }, (_, i) => bent(a[0] + ((b[0] - a[0]) * i) / 24, a[1] + ((b[1] - a[1]) * i) / 24)).join("L");
const GRID = Array.from({ length: 9 }, (_, i) => i / 4);

/** A square and its image under a bent map. The smaller the square, the closer the ratio of the areas to the determinant. */
export default function Cube() {
  const [[x, y], setAt] = useState<[number, number]>([0.2, 0.5]);
  const [s, setS] = useState(5);
  const svg = useRef<SVGSVGElement>(null);
  const side = s / 10;
  const put = (a: number, b: number) => setAt([clamp(Math.round(a * 20) / 20, -1, 0.5), clamp(Math.round(b * 20) / 20, 0, 1.5)]);
  const [a, b, c, d]: [number, number][] = [[x, y], [x + side, y], [x + side, y + side], [x, y + side]];
  return (
    <>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 470 246" className="art" role="group" aria-label="A square and its image">
          {GRID.map((t) => (
            <g key={t}>
              <path className="rl-thin" d={`M${round(X(-1 + t))} ${Y(0)}V${Y(2)}M${X(-1)} ${round(Y(t))}H${X(1)}`} />
              <path className="rl-thin" d={`M${way([-1 + t, 0], [-1 + t, 2])}M${way([-1, t], [1, t])}`} />
            </g>
          ))}
          <path className="rl-wash" d={`M${round(X(x))} ${round(Y(y))}h${round(70 * side)}v${round(-70 * side)}h${round(-70 * side)}Z`} />
          <path className="rl-a" fill="none" d={`M${round(X(x))} ${round(Y(y))}h${round(70 * side)}v${round(-70 * side)}h${round(-70 * side)}Z`} />
          <path className="rl-wash" d={`M${way(a, b)}L${way(b, c)}L${way(c, d)}L${way(d, a)}Z`} />
          <path className="rl-a" fill="none" d={`M${way(a, b)}L${way(b, c)}L${way(c, d)}L${way(d, a)}Z`} />
          <text x={184} y={48} textAnchor="middle">
            φ →
          </text>
          <Grip svg={svg} x={X(x)} y={Y(y)} now={x} min={-1} max={0.5} says={`${x} to the right and ${y} up`} kind="b" label="The corner of the square" move={(px, py) => put((px - 84) / 70, (224 - py) / 70)} nudge={(e, up) => put(x + (up ? 0 : e * 0.05), y + (up ? e * 0.05 : 0))} />
        </svg>
        <Said tall="13em">
          <p>
            The square has the side <Scrub value={s} min={1} max={5} label="The side of the square in tenths" show={(v) => (v / 10).toFixed(1)} on={setS} />.
          </p>
          <p className="big">Its image has {(image(x, side) / side ** 2).toFixed(3)} times the area.</p>
          <p>The determinant at the corner is {Math.exp(2 * x).toFixed(3)}.</p>
          <p>Move the square to the right, and then up. Which of the two changes the area of the image?</p>
        </Said>
      </div>
      <p className="lab">The map is φ(x, y) = (eˣ cos y, eˣ sin y). Its determinant is e²ˣ.</p>
    </>
  );
}
