"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { Said } from "../ana-complex/plane";
import { Arrow } from "./arrow";
import { degrees, measured, written, type Pair } from "./complex";
import "./complex.css";

type Three = [Pair, Pair, Pair];
const BEGIN: Three[] = [[[1, 1], [2, 1], [3, 1]], [[6, 5], [7, 4], [8, 3]], [[2, 1], [4, 1], [8, 1]]];
const NAMES = ["three squares", "almost", "try to make 45°"];
const S = 46; // one square of the paper
const at = ([x, y]: Pair): [number, number] => [20 + x * S, 266 - y * S];
const [CX, CY, R] = [220, 180, 150];
const dir = (deg: number, r = R): [number, number] => [CX + r * Math.cos((deg * Math.PI) / 180), CY - r * Math.sin((deg * Math.PI) / 180)];
const xy = ([x, y]: [number, number]) => `${x.toFixed(1)} ${y.toFixed(1)}`;
const EXACT: Record<number, string> = { 0: "no angle at all", 45: "half a right angle", 90: "a right angle", 135: "a right angle and a half", 180: "two right angles", 225: "two right angles and a half", 270: "three right angles" };

/** Three arrows on squared paper. Their angles are put one after the other, and the product of the three numbers decides what no protractor can. */
export default function Protractor() {
  const [z, set] = useState<Three>(BEGIN[0]);
  const svg = useRef<SVGSVGElement>(null);
  const low = z.every((p) => p[1] === 1);
  const chosen = BEGIN.findIndex((b) => b.join() === z.join());
  const put = (i: number, x: number, y: number) => {
    let p: Pair = [clamp(Math.round(x), 0, 8), clamp(Math.round(y), 0, 5)];
    if (!p[0] && !p[1]) p = [1, 0];
    if (p.join() !== z[i].join()) set(z.map((q, k) => (k === i ? p : q)) as Three);
  };
  const m = measured(z);
  const ends = [0, degrees(z[0]), degrees(z[0]) + degrees(z[1]), m.sum];
  const factors = z.map((p) => (p[0] && p[1] ? `(${written(p)})` : written(p)));
  // Arrows that end in one point: their rings lie on one another, so the names stand side by side.
  const name = (i: number) => z.map((p, k) => (p.join() === z[i].join() ? k + 1 : 0)).filter(Boolean).join(", ");
  return (
    <>
      <p>Three arrows on squared paper. Pull their ends from crossing to crossing. In the second drawing their angles are laid one after the other.</p>
      <Choose names={NAMES} at={chosen} on={(i) => set(BEGIN[i])} label="Three arrows to begin with" />
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 420 290" className="art art--square" role="group" aria-label="Three arrows on squared paper">
          <path className="cx-paper" d={Array.from({ length: 9 }, (_, i) => `M${20 + i * S} 36V266`).join("") + Array.from({ length: 6 }, (_, i) => `M20 ${266 - i * S}H388`).join("")} />
          {z.map((p, i) => (
            <Arrow key={i} from={at([0, 0])} to={at(p)} kind="thin" short={9} />
          ))}
          {z.map((p, i) => (
            <Grip key={i} svg={svg} x={at(p)[0]} y={at(p)[1]} now={p[0]} min={0} max={8} says={written(p)} kind="b" label={`Arrow ${i + 1}`} move={(x, y) => put(i, (x - 20) / S, (266 - y) / S)} nudge={(d, up) => (up ? put(i, p[0], p[1] + d) : put(i, p[0] + d, p[1]))} />
          ))}
          {z.map((p, i) => (
            <text key={i} className="cx-name" x={at(p)[0] + 12} y={at(p)[1] - 12} data-start="">
              {z.findIndex((q) => q.join() === p.join()) === i && name(i)}
            </text>
          ))}
        </svg>
        <svg viewBox="0 0 440 360" className="art art--square" role="img" aria-label={`Together ${dec(m.sum, 2)} degrees`}>
          {[0, 1, 2].map((i) => {
            const [a, b] = [ends[i], ends[i + 1]];
            return b - a > 0.01 && <path key={i} className={`cx-sector cx-sector--${i}`} d={`M${CX} ${CY}L${xy(dir(a))}A${R} ${R} 0 0 0 ${xy(dir(b))}Z`} />;
          })}
          <circle className="cx-circle" cx={CX} cy={CY} r={R} />
          <path className="guide" d={[0, 45, 90, 135].map((a) => `M${xy(dir(a, R + 14))}L${xy(dir(a + 180, R + 14))}`).join("")} />
          {ends.slice(0, 3).map((a, i) => (
            <Arrow key={i} from={[CX, CY]} to={dir(a)} kind="thin" />
          ))}
          <Arrow from={[CX, CY]} to={dir(m.sum)} />
          {[0, 1, 2].map((i) => {
            const mid = (ends[i] + ends[i + 1]) / 2;
            return (
              ends[i + 1] - ends[i] > 9 && (
                <text key={i} className="cx-small" x={dir(mid, 108)[0]} y={dir(mid, 108)[1] + 6}>
                  {i + 1}
                </text>
              )
            );
          })}
        </svg>
      </div>
      <Said tall="8em">
        <p className="big">{m.exact ? `Exactly ${EXACT[m.near]}.` : m.close ? `Nearly ${EXACT[m.near]}, but not exactly.` : `About ${dec(m.sum, 1)}°.`}</p>
        <p>
          {factors.join(" · ")} = <b>{written(m.product)}</b>.{" "}
          {m.exact
            ? m.product[0] === 0
              ? "The real part is 0. So the product points straight up or straight down."
              : m.product[1] === 0
                ? "The imaginary part is 0. So the product lies on the line."
                : "The two parts have the same size. So the product points along a diagonal of the squares."
            : m.close
              ? `The protractor shows ${dec(m.sum, 2)}°. The product is known exactly, and it does not ${m.near % 90 ? "lie on a diagonal" : m.near % 180 ? "point straight up or down" : "lie on the line"}.`
              : low
                ? "Keep the arrows at the height 1, and pull them to exactly half a right angle. If the order of the arrows does not count, there are two ways on this paper."
                : "Pull until the sum is a multiple of 45°, and see how the product tells you."}
        </p>
      </Said>
    </>
  );
}
