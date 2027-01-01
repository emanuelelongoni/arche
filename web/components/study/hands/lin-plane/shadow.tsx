"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { round, Said } from "../ana-shared/plot";
import { Arrow } from "../set-complex/arrow";
import "../set-complex/complex.css";
import { shadow, type Point } from "./plane";
import { plain } from "./table";

const [W, H, UNIT] = [600, 520, 40];
const at = ([x, y]: Point): [number, number] => [round(W / 2 + x * UNIT), round(H / 2 - y * UNIT)];
const by = (t: number, [x, y]: Point): Point => [t * x, t * y];
const RANGE = Array.from({ length: 17 }, (_, i) => i - 8);

/** A basket, a list of prices, and the shadow of the one on the line of the other. */
export default function Shadow() {
  const [p, price] = useState<Point>([3, 2]);
  const [q, fill] = useState<Point>([1, 4]);
  const [been, keep] = useState<Point[]>([]);
  const svg = useRef<SVGSVGElement>(null);
  const { dot, long, t, length } = shadow(p, q);
  const u: Point = [-p[1] / long, p[0] / long];
  const across = (m: number) => {
    const c = by(m / (long * long), p);
    return `M${at([c[0] - 14 * u[0], c[1] - 14 * u[1]]).join(" ")}L${at([c[0] + 14 * u[0], c[1] + 14 * u[1]]).join(" ")}`;
  };
  const levels = Array.from({ length: 21 }, (_, i) => 6 * (i - 10));
  const putP = (x: number, y: number) => {
    const n: Point = [clamp(Math.round(x), -4, 4), clamp(Math.round(y), -4, 4)];
    if ((n[0] || n[1]) && (n[0] !== p[0] || n[1] !== p[1])) {
      price(n);
      keep([]);
    }
  };
  const putQ = (x: number, y: number) => {
    const n: Point = [clamp(Math.round(x), -6, 6), clamp(Math.round(y), -5, 5)];
    if (n[0] === q[0] && n[1] === q[1]) return;
    keep((b) => [...b.filter((v) => (v[0] !== q[0] || v[1] !== q[1]) && (v[0] !== n[0] || v[1] !== n[1])), q]);
    fill(n);
  };
  const real = (f: (x: number, y: number) => void) => (x: number, y: number) => f((x - W / 2) / UNIT, (H / 2 - y) / UNIT);
  const foot = by(t, p);
  const equal = been.filter((b) => shadow(p, b).dot === dot).length + 1;
  const term = (a: number, b: number) => `${a < 0 ? `(${plain(a)})` : plain(a)} · ${b < 0 ? `(${plain(b)})` : plain(b)}`;
  return (
    <>
      <p>
        Pull the basket <i>q</i>. Each basket leaves its price behind. Find two more that cost as much as the first one. Then pull the prices <i>p</i>, and look again. Negative numbers are allowed: if apples have a positive price, whoever gives them back gets money.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square ln-clip" role="group" aria-label="The basket q, the prices p, the lines of equal cost and the shadow">
          <path className="ln-grid" d={RANGE.map((n) => `M${at([n, 0])[0]} 0V${H}M0 ${at([0, n])[1]}H${W}`).join("")} />
          <path className="ln-level" d={levels.map(across).join("")} />
          <path className="ln-level ln-level--now" d={across(dot)} />
          <path className="ln-fall" d={`M${at(by(-12 / long, p)).join(" ")}L${at(by(12 / long, p)).join(" ")}`} />
          {dot !== 0 && <path className="ln-shadow" d={`M${at([0, 0]).join(" ")}L${at(foot).join(" ")}`} />}
          {been.map((b) => {
            const cost = shadow(p, b).dot;
            return (
              <text key={b.join()} className={cost === dot ? "ln-tag ln-tag--same" : "ln-tag"} x={at(b)[0]} y={at(b)[1] + 7}>
                {plain(cost)}
              </text>
            );
          })}
          <Arrow from={at([0, 0])} to={at(p)} kind="b" short={9} />
          <Arrow from={at([0, 0])} to={at(q)} short={9} />
          <text className="cx-name" x={at(p)[0] + 22} y={at(p)[1] + 26}>
            p
          </text>
          <text className="cx-name" x={clamp(at(q)[0] + 22, 14, W - 14)} y={clamp(at(q)[1] - 12, 20, H - 10)}>
            q
          </text>
          <Grip svg={svg} x={at(p)[0]} y={at(p)[1]} now={p[0]} min={-4} max={4} says={`${p[0]}, ${p[1]}`} kind="b" label="The prices p" move={real(putP)} nudge={(s, up) => (up ? putP(p[0], p[1] + s) : putP(p[0] + s, p[1]))} />
          <Grip svg={svg} x={at(q)[0]} y={at(q)[1]} now={q[0]} min={-6} max={6} says={`${q[0]}, ${q[1]}`} kind="a" label="The basket q" move={real(putQ)} nudge={(s, up) => (up ? putQ(q[0], q[1] + s) : putQ(q[0] + s, q[1]))} />
        </svg>
        <Said tall="16em">
          <p className="big">
            <i>p</i> · <i>q</i> = {plain(dot)}
          </p>
          <p>
            {term(p[0], q[0])} + {term(p[1], q[1])} = {plain(dot)}
          </p>
          <p>
            {dot
              ? `Length of p: about ${dec(long, 3)}. Shadow of q: about ${dec(length, 3)}. Without rounding, the product of the two is ${plain(dot)}.`
              : q[0] || q[1]
                ? "The shadow is a single point. The two arrows stand at a right angle."
                : "The basket is empty."}
          </p>
          {equal > 2 && (
            <p>
              {["Three", "Four", "Five", "Six"][equal - 3] ?? equal} baskets for {plain(dot)} {Math.abs(dot) === 1 ? "coin" : "coins"}. They lie on one line.
            </p>
          )}
          {dot < 0 && <p>The shadow falls on the other side of 0, so it counts as negative.</p>}
        </Said>
      </div>
    </>
  );
}
