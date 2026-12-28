"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { Axes, Board, plane } from "../ana-plane/parts";
import { LARGEST, STRAIGHT, SUM, best, num, type Pair } from "../ana-plane/two";

const LENGTHS = [LARGEST, SUM, STRAIGHT];
const p = plane(230, 200, 80);
/** The reader's vector, the length, and a measurement. The measurement is given by the point of its line that is nearest to 0. */
const own = kept({ x: [2, 1] as Pair, l: 0, foot: [0.5, 0.5] as Pair, c: 0 });
const show2 = (f: Pair) => `${num(f[0])} a ${f[1] < 0 ? "−" : "+"} ${num(Math.abs(f[1]))} b`;

/** The line on which a measurement shows 1, and the ball: the reader moves the line (`line`), or chooses one more value (`extend`). */
export default function Touch({ show = "line" }: { show?: "line" | "extend" }) {
  const { x, l, foot, c } = own.use();
  const box = useRef<SVGSVGElement>(null);
  const how = LENGTHS[l];
  const long = how.of(x);
  const ends = best(x, how);
  // One more direction: y is not a multiple of x.
  const y: Pair = x[0] !== 0 ? [0, 1] : [1, 0];
  const allowed = ends.map((f) => f[0] * y[0] + f[1] * y[1]).sort((a, b) => a - b);
  const m2 = foot[0] ** 2 + foot[1] ** 2;
  /** The measurement with f(x) = ‖x‖ and f(y) = c. */
  const extended: Pair = x[0] !== 0 ? [(long - c * x[1]) / x[0], c] : [c, long / x[1]];
  const f: Pair = show === "line" ? [foot[0] / m2, foot[1] / m2] : extended;
  const size = how.dual(f);
  const honest = size <= 1 + 1e-9;
  const value = f[0] * x[0] + f[1] * x[1];
  const full = Math.abs(value - long) < 0.005;
  const near: Pair = [f[0] / (f[0] ** 2 + f[1] ** 2), f[1] / (f[0] ** 2 + f[1] ** 2)];
  const line = [-9, 9].map((t): Pair => [near[0] - t * f[1], near[1] + t * f[0]]);
  const unit: Pair = [x[0] / long, x[1] / long];
  const pull = (u: number, v: number) => {
    const q: Pair = [clamp(Math.round(u * 4) / 4, -2.5, 2.5), clamp(Math.round(v * 4) / 4, -2.25, 2.25)];
    if (q[0] || q[1]) own.set({ x: q });
  };
  const shift = (u: number, v: number) => {
    let q: Pair = [Math.round(u * 20) / 20, Math.round(v * 20) / 20];
    const r = Math.hypot(...q);
    if (r < 0.2 || r > 2.6) return;
    // A line that nearly touches the ball is set down on it.
    const s = how.dual([q[0] / r ** 2, q[1] / r ** 2]);
    if (Math.abs(s - 1) < 0.05) q = [q[0] * s, q[1] * s];
    own.set({ foot: q });
  };
  const [xx, xy] = p.at(x);
  const [fx, fy] = p.at(foot);
  return (
    <>
      <p>
        {show === "line"
          ? "The broad line holds all vectors for which your measurement shows 1. Move it, and move the vector x. Is there an honest measurement that shows the full length of x?"
          : "Your vector again, with your length. On its line the measurement is fixed. Choose one more value c, for the vector y."}
      </p>
      <Choose names={LENGTHS.map((k) => k.name)} at={l} on={(i) => own.set({ l: i })} label="The length" />
      <div className="duo">
        <Board
          box={box}
          label="The ball of all vectors of length at most 1, a vector, and the line on which the measurement shows 1"
          over={
            <>
              {show === "line" && <Grip svg={box} x={fx} y={fy} now={Math.round(size * 100) / 100} min={0} max={8} says={show2(f)} kind="b" label="The line of the measurement" move={(u, v) => shift(...p.back(u, v))} nudge={(d, up) => (up ? shift(foot[0], foot[1] + d / 10) : shift(foot[0] + d / 10, foot[1]))} />}
              <Grip svg={box} x={xx} y={xy} now={x[0]} min={-2.5} max={2.5} says={`(${dec(x[0])}, ${dec(x[1])})`} kind="a" label="The vector x" move={(u, v) => pull(...p.back(u, v))} nudge={(d, up) => (up ? pull(x[0], x[1] + d / 4) : pull(x[0] + d / 4, x[1]))} />
            </>
          }
        >
          <Axes p={p} />
          <path className="pl-fill" d={p.ball(how)} />
          <path className="pl-line pl-line--dash" d={p.path([[0, 0], x])} />
          <path className="pl-line pl-line--b" d={p.path(line)} />
          <circle cx={p.at(unit)[0]} cy={p.at(unit)[1]} r={6} className="found" />
          <text x={clamp(xx + 20, 20, 440)} y={clamp(xy - 10, 20, 390)} className="sym">
            x
          </text>
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {show === "extend" && (
            <p>
              <i>c</i> = <Scrub value={c} min={-1.5} max={1.5} step={0.1} label="The value for y" show={(v) => num(v)} on={(v) => own.set({ c: allowed.find((e) => Math.abs(e - v) < 0.05) ?? Math.round(v * 10) / 10 })} /> for <i>y</i> = ({y[0]}, {y[1]})
            </p>
          )}
          <p>
            f(a, b) = {show2(f)}. For x = ({num(x[0])},&nbsp;{num(x[1])}) it shows {num(value)}, and x has the length {num(long)}.
          </p>
          <p className="big">{!honest ? "Not honest: the line cuts into the ball." : full ? "Honest, and it shows the full length." : "Honest, but it shows too little."}</p>
          {show === "line" ? (
            <p>
              {!honest
                ? `Inside the ball there are vectors, shorter than 1, for which it shows 1. Its norm is ${num(size)}.`
                : full
                  ? "The line touches the ball at the point in the direction of x."
                  : size < 1 - 1e-9
                    ? "The line does not even touch the ball. Push it nearer."
                    : "The line touches the ball, but not in the direction of x. Turn it."}
            </p>
          ) : (
            <p>
              {allowed[1] - allowed[0] < 1e-9
                ? `Only one value is honest here, c = ${num(allowed[0])}. The ball has only one line that touches it at this point.`
                : `Every c from ${num(allowed[0])} to ${num(allowed[1])} is honest. At this corner of the ball the line may be turned.`}
              {" Now move x, or change the length."}
            </p>
          )}
          {show === "line" && (
            <p className="hands__acts">
              <button
                type="button"
                className="drill__link"
                onClick={() => {
                  const g: Pair = [(ends[0][0] + ends[1][0]) / 2, (ends[0][1] + ends[1][1]) / 2];
                  const r = g[0] ** 2 + g[1] ** 2;
                  own.set({ foot: [g[0] / r, g[1] / r] });
                }}
              >
                Show me one
              </button>
            </p>
          )}
        </div>
      </div>
    </>
  );
}
