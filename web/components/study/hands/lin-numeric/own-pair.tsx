"use client";

import { useRef } from "react";
import { Grip, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { send, unit, type Vec } from "../lin-svd/plane";
import { condition, gain, inverse, judge, len, minus, pair } from "./calc";

/** The reader's own pair of equations x + s y = sx + y = 1 + s, the directions of the right side and of its error, and an answer handed in. */
const own = kept({ s: 0.67, b: 20, e: 80, y: [1.6, 0.4] as Vec });
const S = 150;
const [CX, CY] = [230, 200];
const at = ([x, y]: Vec, k = S) => `${(CX + x * k).toFixed(1)} ${(CY - y * k).toFixed(1)}`;
const ROUND = Array.from({ length: 181 }, (_, i) => unit(i * 2));
const percent = (v: number) => (v >= 9.95 ? dec(v, 0) : v >= 0.095 ? dec(v, 1) : dec(v, 3));
/** A promise is rounded up, so that what is shown is never less than the bound. */
const atMost = (v: number) => {
  const n = v >= 9.95 ? 0 : v >= 0.095 ? 1 : 3;
  return dec(Math.ceil(v * 10 ** n - 1e-9) / 10 ** n, n);
};
const near = (x: number, to: number) => Math.abs(x - to) < 1.5;

function Entry({ s }: { s: number }) {
  return (
    <p>
      Your equations are <i>x</i> + <Scrub value={s} min={0} max={0.99} step={0.01} px={4} show={(v) => dec(v)} label="The entry beside the diagonal" on={(v) => own.set({ s: Math.round(v * 100) / 100 })} /> <i>y</i> = <i>p</i> and {dec(s)} <i>x</i> + <i>y</i> = <i>q</i>. The condition number is κ = {dec(condition(s), condition(s) > 20 ? 0 : 1)}.
    </p>
  );
}

function ErrorOf() {
  const { s, b, e } = own.use();
  const [left, right] = [useRef<SVGSVGElement>(null), useRef<SVGSVGElement>(null)];
  const m = inverse(pair(s));
  const [k, g] = [condition(s), gain(pair(s), unit(b), unit(e))];
  // The ellipse of the answers, drawn so that its long half axis has the length 1.
  const small = (v: Vec): Vec => send(m, v).map((x) => x * (1 - s)) as Vec;
  const angle = (px: number, py: number) => ((Math.atan2(CY - py, px - CX) * 180) / Math.PI + 360) % 360;
  /** Whole degrees, and the two diagonals catch the hand. */
  const put = (a: number) => {
    const d = Math.round((a - 45) / 90) * 90 + 45;
    return ((near(a, d) ? d : Math.round(a)) + 360) % 360;
  };
  const arm = (key: "b" | "e", v: number) => ({ x: CX + unit(v)[0] * S, y: CY - unit(v)[1] * S, now: v, min: 0, max: 359, says: `${v} degrees`, move: (x: number, y: number) => own.set({ [key]: put(angle(x, y)) }), nudge: (d: number) => own.set({ [key]: (v + d + 360) % 360 }) });
  const [p, q] = [small(unit(b)), small(unit(e))];
  return (
    <>
      <Entry s={s} />
      <div className="duo duo--even">
        <svg ref={left} viewBox="0 0 460 400" className="art art--square" role="group" aria-label="The directions of the right side and of its error">
          <circle className="goal" cx={CX} cy={CY} r={S} style={{ stroke: "var(--moss)" }} />
          <path className="hop hop-a" d={`M${at([0, 0])}L${at(unit(b))}`} />
          <path className="hop hop-b" d={`M${at([0, 0])}L${at(unit(e))}`} />
          <Grip svg={left} {...arm("b", b)} kind="a" label="Direction of the right side" />
          <Grip svg={left} {...arm("e", e)} kind="b" label="Direction of its error" />
          <text x={CX} y={394}>
            right side and its error
          </text>
        </svg>
        <svg ref={right} viewBox="0 0 460 400" className="art art--square" role="img" aria-label="The answer and its error">
          <path className="goal" style={{ stroke: "var(--moss)" }} d={`M${ROUND.map((u) => at(small(u))).join("L")}`} />
          <path className="hop hop-a" d={`M${at([0, 0])}L${at(p)}`} />
          <path className="hop hop-b" d={`M${at([0, 0])}L${at(q)}`} />
          <circle cx={CX + p[0] * S} cy={CY - p[1] * S} r={6} className="dot-a" />
          <circle cx={CX + q[0] * S} cy={CY - q[1] * S} r={6} className="dot-b" />
          <text x={CX} y={394}>
            answer and its error
          </text>
        </svg>
      </div>
      <p className="lab">In the circle only directions are shown. The green arm is the thing itself, the other one its error, drawn on a scale of its own.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.5em" } as React.CSSProperties}>
        <p className="big">
          An error of 1% in the right side becomes one of about {percent(g)}% in the answer.
        </p>
        <p>
          {s === 0
            ? "Your matrix keeps all lengths. No direction is better or worse than another."
            : b % 180 === 45 && e % 180 === 135
              ? "This is the worst that can happen: κ times as much. The right side lies on the direction that is stretched most, and the error on the one that is squeezed."
              : b % 180 === 135 && e % 180 === 45
                ? "This is the best that can happen. The answer is better than the data, and nobody has earned it."
                : g > 1
                  ? `With other directions it could be as much as κ times 1%, about ${percent(k)}%.`
                  : "Here the answer is no worse than the data. With other directions it could be."}
        </p>
      </div>
    </>
  );
}

function Answer() {
  const { s, y } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const j = judge(s, y);
  const [K, OX, OY] = [130, 60, 330];
  const px = ([a, b]: Vec) => `${(OX + a * K).toFixed(1)} ${(OY - b * K).toFixed(1)}`;
  const put = (a: number, b: number) => own.set({ y: [clamp(Math.round(a * 100) / 100, 0, 2.2), clamp(Math.round(b * 100) / 100, 0, 2.2)] });
  // The two lines, x + s y = 1 + s and s x + y = 1 + s, as far as the picture goes.
  const lines: [Vec, Vec][] = [
    [[1 + s + 0.3 * s, -0.3], [1 + s - 2.5 * s, 2.5]],
    [[-0.3, 1 + s + 0.3 * s], [2.5, 1 + s - 2.5 * s]],
  ];
  return (
    <>
      <Entry s={s} />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 400" className="art art--square" role="group" aria-label="Two lines, and an answer that can be moved">
          <defs>
            <clipPath id="own-pair-field">
              <rect x={10} y={5} width={440} height={365} />
            </clipPath>
          </defs>
          <g clipPath="url(#own-pair-field)">
            {lines.map(([a, b], i) => (
              <path key={i} className="goal" style={{ stroke: "var(--moss)", strokeWidth: 3 }} d={`M${px(a)}L${px(b)}`} />
            ))}
            <path className="guide" d={`M${px([1, 1])}L${px(y)}`} />
          </g>
          <circle cx={OX + K} cy={OY - K} r={6} style={{ fill: "var(--ink)" }} />
          <Grip svg={svg} x={OX + y[0] * K} y={OY - y[1] * K} now={y[0]} min={0} max={2.2} says={`${dec(y[0])} and ${dec(y[1])}`} kind="b" label="An answer that is handed in" move={(a, b) => put((a - OX) / K, (OY - b) / K)} nudge={(d, u) => (u ? put(y[0], y[1] + d / 50) : put(y[0] + d / 50, y[1]))} />
          <text x={230} y={394}>
            the true answer is the dark point, (1, 1)
          </text>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            {j.error === 0 ? "This is the true answer." : j.back < 0.01 && j.error > 0.3 ? "Nearly fits, and is far away." : j.back < 0.01 ? "Nearly fits." : "Does not fit."}
          </p>
          <p>
            The answer ({dec(y[0])}, {dec(y[1])}) is wrong by about {percent(j.error * 100)}%. It solves exactly a system that differs from yours by about {percent(j.back * 100)}%.
          </p>
          <p>
            {j.error === 0
              ? "Now pull it away along the lines, and then across them."
              : j.bound === null
                ? `Here ε times κ is about ${dec(j.back * condition(s))}, which is not less than 1. The theorem promises nothing.`
                : `From this and κ the theorem promises an error of at most ${atMost(j.bound * 100)}%.`}
          </p>
          {len(minus(y, [1, 1])) > 0 && s < 0.9 && <p className="lab">Make the entry larger, and see how far away an answer can lie that nearly fits.</p>}
        </div>
      </div>
    </>
  );
}

/** The reader's own pair of equations: how an error of the right side is enlarged (`error`), and what a residual says about an answer (`answer`). */
export default function OwnPair({ show = "error" }: { show?: "error" | "answer" }) {
  return show === "error" ? <ErrorOf /> : <Answer />;
}
