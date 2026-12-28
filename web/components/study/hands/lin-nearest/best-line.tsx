"use client";

import { useRef } from "react";
import { Choose, Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { say } from "../lin-det/parts";
import { Ratio } from "../lin-shared/parts";
import { mean } from "./right";
import "./parts.css";

/** The heights of the reader's line at x = -1 and at x = 1, in twelfths. */
const own = kept({ l: -4, r: 9 });
const [CX, CY, X, Y] = [240, 290, 190, 170];
const GIVEN = [
  { name: "through the vertex, flat", l: 0, r: 0 },
  { name: "through both ends", l: 12, r: 12 },
  { name: "right height, tilted", l: -4, r: 12 },
];
const at = (x: number, y: number) => `${(CX + x * X).toFixed(1)} ${(CY - y * Y).toFixed(1)}`;
const three = (n: number) => (Math.round(n * 1000) / 1000).toString();

/** The reader's own line beside the parabola, with the average of the squares and the two right angles. */
export default function BestLine() {
  const svg = useRef<SVGSVGElement>(null);
  const { l, r } = own.use();
  const [a, b] = [(l + r) / 24, (r - l) / 24];
  const xs = Array.from({ length: 41 }, (_, i) => -1 + i / 20);
  const [high, tilt] = [2 / 3 - 2 * a, (-2 * b) / 3];
  const [flat, level] = [l === r, l + r === 8];
  const grip = (side: "l" | "r") => {
    const n = side === "l" ? l : r;
    const put = (k: number) => clamp(k, -8, 16) !== n && own.set({ [side]: clamp(k, -8, 16) });
    return { x: CX + (side === "l" ? -X : X), y: CY - (n / 12) * Y, now: n, min: -8, max: 16, says: dec(n / 12), move: (_: number, y: number) => put(Math.round(((CY - y) / Y) * 12)), nudge: (d: number) => put(n + d) };
  };
  return (
    <>
      <p>Pull the two ends of the line. Can you find the best one with the two products alone? Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.l === l && g.r === r)} on={(i) => own.set({ l: GIVEN[i].l, r: GIVEN[i].r })} label="A line to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 480 440" className="art art--square" role="group" aria-label={`The parabola and the line with the height ${dec(a)} at 0 and the slope ${dec(b)}`}>
          <path className="axis" d={`M0 ${CY}H480M${CX} 0V440`} />
          {xs.map((x) => (
            <path key={x} className={x * x < a + b * x ? "miss" : "miss miss-up"} d={`M${at(x, x * x)}L${at(x, a + b * x)}`} />
          ))}
          <path className="parabola" d={`M${xs.map((x) => at(x, x * x)).join("L")}`} />
          <path className="own-line" d={`M${at(-1, l / 12)}L${at(1, r / 12)}`} />
          <Grip svg={svg} kind="a" label="Height of the line at −1" {...grip("l")} />
          <Grip svg={svg} kind="a" label="Height of the line at 1" {...grip("r")} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p>{say("Let *f* be the parabola minus your line.")}</p>
          <p>
            ⟨<i>f</i>, 1⟩ {level ? "= 0" : high > 0 ? "is positive: the line lies too low." : "is negative: the line lies too high."}
            <br />⟨<i>f</i>, <i>x</i>⟩ {flat ? "= 0" : tilt > 0 ? "is positive: tilt the line up to the right." : "is negative: tilt the line down to the right."}
          </p>
          <p className="big">{flat && level ? "Two right angles. This is the best line." : `The average of the squares is about ${three(mean(a, b))}.`}</p>
          <p>
            {flat && level
              ? <>The average of the squares is <Ratio v={[4, 45]} />, about 0.089. No other line reaches it.</>
              : say("The best line has about 0.089. The rest is what Pythagoras adds: the average of the squares of the differences between your line and the best one.")}
          </p>
        </div>
      </div>
    </>
  );
}
