"use client";

import { useRef } from "react";
import { contour, frame, trace, type Vec } from "../contours";
import { Choose, Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { crossing, LANDS, small, solvable } from "./lines-heights";
import "./maps.css";

const own = kept({ land: 0, at: LANDS[0].begin });
const S = 450;
/** Two decimals, and for a number near 0 as many as it takes to tell it from 0. */
const sign = (v: number) => dec(small(v) ? 0 : v, small(v) || Math.abs(v) >= 0.1 ? 2 : Math.ceil(-Math.log10(Math.abs(v))) + 1);
/** The line of the first landscape that crosses itself, inside the drawing. */
const SELF = crossing().filter(([x, y]) => x >= LANDS[0].box.x[0] && y >= LANDS[0].box.y[0]);

/** What the line does at a place where the ground is level, in each of the four landscapes. */
const LEVEL = [(x: number) => (x === 0 ? "In this landscape the line does cross itself there." : "Near this place the line is a single point, the bottom of the hollow. The rest of this height is a straight line far away."), () => "Here the line is a single point.", () => "", () => "And here the line goes straight on, as if nothing had happened: it is y = x."];

/** A point that the reader moves, the line of its height, and for which unknown one can solve there. */
export default function HeightLine() {
  const { land, at } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const l = LANDS[land];
  const { X, Y, P, back } = frame(l.box, S, S, 5, 5);
  const [x, y] = at;
  const h = l.f(x, y);
  const [fx, fy] = [l.fx(x, y), l.fy(x, y)];
  const can = solvable(l, at);
  const put = (px: number, py: number) => {
    const to = (v: number, [lo, hi]: [number, number]) => clamp(Math.round(v / l.step) / Math.round(1 / l.step), lo, hi);
    own.set({ at: [to(px, l.box.x), to(py, l.box.y)] });
  };
  // The line that touches: Fx s + Fy t = 0.
  const n = Math.hypot(fx, fy);
  const [s, t] = n ? [(-fy / n) * 0.8, (fx / n) * 0.8] : [0, 0];
  return (
    <>
      <p>Move the point. The strong line has the same height as your point.</p>
      <Choose names={LANDS.map((a) => a.name)} at={land} on={(i) => own.set({ land: i, at: LANDS[i].begin })} label="A landscape" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label={`Contour lines of ${l.says}, and the one through the point`}>
          {l.heights.map((k) => (
            <path key={k} className={`land${k < 0 ? " land--low" : ""}`} d={land === 0 && k === 0 ? `M${SELF.map(P).join("L")}` : trace(contour(l.f, k, l.box, 56), P)} />
          ))}
          <path className="drawn" d={land === 0 && small(h) ? `M${SELF.map(P).join("L")}` : trace(contour(l.f, small(h) ? 0 : h, l.box, 90), P)} />
          {n > 1e-9 && <path className="touch" d={`M${P([x - s, y - t])}L${P([x + s, y + t])}`} />}
          <Grip svg={svg} x={X(x)} y={Y(y)} now={x} says={`x is ${dec(x, 1)}, y is ${dec(y, 1)}`} kind="a" label="Your point" move={(px, py) => put(...back(px, py))} nudge={(d, up) => put(x + (up ? 0 : d * l.step), y + (up ? d * l.step : 0))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p>
            <i>F</i> = {l.says}. At your point ({dec(x, 1)}, {dec(y, 1)}) the height is {sign(h)}, and <i>F</i>
            <sub>x</sub> = {sign(fx)}, <i>F</i>
            <sub>y</sub> = {sign(fy)}.
          </p>
          <p className="big">
            {can.x && can.y ? `Near your point y is a function of x, with the slope ${sign(-fx / fy)}.` : can.y ? "Near your point y is a function of x, and the line is level there." : can.x ? "Near your point x is a function of y." : "Both are 0. The theorem says nothing."}
          </p>
          <p>
            {can.x && can.y
              ? "You could also solve for x, for the other derivative is not 0 either."
              : can.y
                ? "About solving for x the theorem says nothing."
                : can.x
                  ? land === 2
                    ? "About y the theorem says nothing. In this landscape y is a function of x all the same, but one without a slope at this point."
                    : "The line goes straight up here. About y the theorem says nothing."
                  : LEVEL[land](x)}
          </p>
        </div>
      </div>
    </>
  );
}
