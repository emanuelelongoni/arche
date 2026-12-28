"use client";

import { useRef } from "react";
import { Choose, Grip, kept } from "../kit";
import { clamp } from "../numbers";
import { isWhole, q, traceNorm } from "./field";
import { Axes, Dots, Rat, root } from "./parts";
import "./whole.css";

const own = kept({ d: 13, x: 3, y: 2 });
const FIELDS = [13, 3, -3, 45, 8];
const WHY: Record<number, string> = {
  13: "Here 13 leaves the remainder 1 modulo 4, so the halves in the middle of the squares are whole.",
  3: "Here 3 leaves the remainder 3 modulo 4, and only the corners are whole.",
  [-3]: "Here −3 leaves the remainder 1 modulo 4. The three corners 0, 1 and (1 + √(−3))⁄2 form an equilateral triangle in the complex plane.",
  45: "The rule asks for a d without square factors, and 45 is 9 · 5. This is the field of √5. So sixths of √45 are halves of √5, and there are whole numbers with a 6 below.",
  8: "The rule asks for a d without square factors, and 8 is 4 · 2. This is the field of √2, and √8⁄2 is √2.",
};
const [W, U] = [9, 24];

/** The field of √d: the reader pulls a point x + y√d in steps of a sixth, and the page says whether it is whole. */
export default function Missed() {
  const { d, x, y } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const put = (x: number, y: number) => own.set({ x: clamp(Math.round(x), -W, W), y: clamp(Math.round(y), -W, W) });
  const { trace, norm } = traceNorm(x, y, 6, d);
  const whole = isWhole(x, y, 6, d);
  const X = q(x, 6);
  const Y = q(y, 6);
  return (
    <>
      <p>
        Pull the point. It moves in steps of a sixth, across for the rational part and upwards for the part with {root(d)}.
      </p>
      <Choose names={FIELDS.map((f) => root(f))} at={FIELDS.indexOf(d)} on={(i) => own.set({ d: FIELDS[i] })} label="The root in the field" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label={`The numbers x + y${root(d)} with x and y in sixths; the whole ones are marked`}>
          <Axes />
          <Dots sx={U} w={W} h={W} r={4} on={(x, y) => isWhole(x, y, 6, d) && (x % 6 || y % 6 ? "more" : true)} />
          <text x={230 + 6 * U + 12} y={254} className="num--goal nt-name">
            1
          </text>
          <text x={230 - 34} y={230 - 6 * U + 6} className="num--goal nt-name">
            {root(d)}
          </text>
          <Grip svg={svg} x={230 + x * U} y={230 - y * U} now={x} min={-W} max={W} says={`${x} sixths and ${y} sixths of ${root(d)}`} kind="b" label="The point" move={(u, v) => put((u - 230) / U, (230 - v) / U)} nudge={(k, upright) => (upright ? put(x, y + k) : put(x + k, y))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">
            {x || !y ? <Rat v={X} /> : null}
            {y ? (
              <>
                {y < 0 ? " − " : x ? " + " : ""}
                {Math.abs(y) !== 6 && (
                  <>
                    <Rat v={q(Math.abs(y), 6)} />{" "}
                  </>
                )}
                {root(d)}
              </>
            ) : null}{" "}
            is {whole ? "whole" : "not whole"}.
          </p>
          <p>
            Twice the rational part is <Rat v={trace} />, and x² − dy² is <Rat v={norm} />.{" "}
            {whole ? (X.d > 1n || Y.d > 1n ? "Both are integers, although the number is written with a fraction." : "Both are integers.") : <>{trace.d > 1n && norm.d > 1n ? "Neither is an integer." : `The ${trace.d > 1n ? "first" : "second"} is not an integer.`}</>}
          </p>
          <p>{WHY[d]}</p>
        </div>
      </div>
    </>
  );
}
