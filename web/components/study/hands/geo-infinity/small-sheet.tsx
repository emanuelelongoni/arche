"use client";

import { type RefObject } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import type { Pt } from "../geo-affine/exact";
import { Dot, Line, Name, Plane, Pull, X, Y, type View } from "../geo-affine/plane";
import { beyond, join, meet, off } from "./picture";
import "./infinity.css";

const FIRST = { x: [5, 7] as Pt, b: 1, c: 10, b2: 5, c2: 7, o: 3, step: 1, wide: 0 };
const own = kept(FIRST);
const l = (x: number): Pt => [x, 1 + x / 4];
const m = (x: number): Pt => [x, 9 - x / 4];
const SHEET: View = { x0: 0, y0: 0, w: 14, h: 10, u: 50 };
const TABLE: View = { x0: -7, y0: -5, w: 28, h: 20, u: 25 };
const mid = (p: Pt, r: Pt): Pt => [(p[0] + r[0]) / 2, (p[1] + r[1]) / 2];
const inside = (p: Pt) => p[0] >= 0 && p[0] <= 14 && p[1] >= 0 && p[1] <= 10;

/** A point that slides on a line, by its place `t` in steps. */
function Slide({ svg, view, at, t, step, lo, hi, label, on }: { svg: RefObject<SVGSVGElement | null>; view: View; at: (t: number) => Pt; t: number; step: number; lo: number; hi: number; label: string; on: (t: number) => void }) {
  const [a, b] = [at(0), at(1)];
  const [dx, dy] = [b[0] - a[0], b[1] - a[1]];
  const put = (v: number) => on(clamp(Math.round(v / step) * step, lo, hi));
  const p = at(t);
  return <Grip svg={svg} x={X(view, p[0])} y={Y(view, p[1])} now={t} min={lo} max={hi} kind="a" label={label} move={(x, y) => put(((view.x0 + x / view.u - a[0]) * dx + (view.y0 + view.h - y / view.u - a[1]) * dy) / (dx * dx + dy * dy))} nudge={(d) => put(t + d * step)} />;
}

const SAY = [
  "Lines b and c through X. They meet l and m in two points.",
  "Join these two points by the line a.",
  "Another point on l and another one on m. Join them by a′.",
  "A line o through the common point of a and a′.",
  "The line b′ joins o ∩ b and the second point on l, and c′ joins o ∩ c and the second point on m.",
  "The common point of b′ and c′, joined with X. This is the line we want.",
];

/** Two lines that meet beside the sheet, a point X, and the drawing in six steps with free choices of the reader's own. */
export default function SmallSheet() {
  const s = own.use();
  const view = s.wide ? TABLE : SHEET;
  const [B, C, B2, C2] = [l(s.b), m(s.c), l(s.b2), m(s.c2)];
  const at = (t: number): Pt => [s.x[0] + (t / 10) * (B[0] - s.x[0]), s.x[1] + (t / 10) * (B[1] - s.x[1])];
  const O = at(s.o);
  const [ll, mm] = [join(l(0), l(1)), join(m(0), m(1))];
  const bad = off(ll, s.x) < 0.3 || off(mm, s.x) < 0.3 ? "X lies on one of the lines, or nearly." : s.b === s.b2 || s.c === s.c2 ? "The first and the second point on a line are the same." : null;
  const r = bad ? null : beyond([l(0), l(1)], [m(0), m(1)], s.x, B, C, B2, C2, O);
  const { S, T, Y: end } = r ?? {};
  const right = !!end && off(join(s.x, end), meet(ll, mm)!) < 1e-6;
  const lost = s.step >= 4 && S && !inside(S) ? "a and a′ meet outside of the sheet" : s.step >= 5 && T && !inside(T) ? "o and c meet outside of the sheet" : s.step >= 6 && end && !inside(end) ? "b′ and c′ meet outside of the sheet" : null;
  const stuck = bad ?? ((s.step >= 4 && !S) || (s.step >= 5 && !T) || (s.step >= 6 && (!end || !right)) ? "Here two points or two lines fall together, or two lines are parallel." : null);
  const n = (k: number) => s.step >= k;
  return (
    <>
      <p>
        Draw it yourself. Do <Scrub value={s.step} min={1} max={6} px={26} label="How many steps" on={(step) => own.set({ step })} /> of the six steps. Every point that you can pull was a free choice, and X was given.
      </p>
      <Choose names={["the sheet", "with the table around it"]} at={s.wide} on={(wide) => own.set({ wide })} label="What you see" />
      <Plane
        view={view}
        grid={false}
        square={false}
        label="Two lines l and m that meet beside the sheet, the point X, and the drawing"
        over={(svg) => (
          <>
            <Pull svg={svg} view={SHEET === view ? view : { ...view }} p={s.x} min={1} max={13} kind="b" label="The point X" on={(x) => own.set({ x: [clamp(x[0], 1, 13), clamp(x[1], 1, 9)] })} />
            <Slide svg={svg} view={view} at={l} t={s.b} step={0.5} lo={0.5} hi={13.5} label="The point of b on l" on={(b) => own.set({ b })} />
            <Slide svg={svg} view={view} at={m} t={s.c} step={0.5} lo={0.5} hi={13.5} label="The point of c on m" on={(c) => own.set({ c })} />
            {n(3) && <Slide svg={svg} view={view} at={l} t={s.b2} step={0.5} lo={0.5} hi={13.5} label="The second point on l" on={(b2) => own.set({ b2 })} />}
            {n(3) && <Slide svg={svg} view={view} at={m} t={s.c2} step={0.5} lo={0.5} hi={13.5} label="The second point on m" on={(c2) => own.set({ c2 })} />}
            {n(4) && !bad && <Slide svg={svg} view={view} at={at} t={s.o} step={1} lo={1} hi={9} label="The point of o on b" on={(o) => own.set({ o })} />}
          </>
        )}
      >
        {!!s.wide && <rect className="geo-sheet" x={X(view, 0)} y={Y(view, 10)} width={14 * view.u} height={10 * view.u} />}
        <Line view={view} a={l(0)} b={l(1)} is="goal" />
        <Line view={view} a={m(0)} b={m(1)} is="goal" />
        {!bad && (
          <>
            <Line view={view} a={s.x} b={B} is="pale" />
            <Line view={view} a={s.x} b={C} is="pale" />
            {n(2) && <Line view={view} a={B} b={C} />}
            {n(3) && <Line view={view} a={B2} b={C2} />}
            {n(4) && S && <Line view={view} a={S} b={O} is="dash" />}
            {n(5) && T && <Line view={view} a={O} b={B2} is="pale" />}
            {n(5) && T && <Line view={view} a={T} b={C2} is="pale" />}
            {n(6) && right && <Line view={view} a={s.x} b={end!} is="other" />}
            {n(4) && S && <Dot view={view} p={S} r={5} />}
            {n(5) && T && <Dot view={view} p={T} r={5} />}
            {n(6) && right && <Dot view={view} p={end!} open r={7} />}
          </>
        )}
        {!bad && (
          <>
            <Name view={view} p={mid(s.x, B)} dx={-14}>b</Name>
            <Name view={view} p={mid(s.x, C)} dx={0}>c</Name>
            {n(2) && <Name view={view} p={mid(B, C)} dx={12} dy={4}>a</Name>}
            {n(3) && <Name view={view} p={mid(B2, C2)} dx={12} dy={4}>a′</Name>}
            {n(4) && S && <Name view={view} p={mid(S, O)} dx={8} dy={-8}>o</Name>}
          </>
        )}
        <Name view={view} p={s.x}>X</Name>
        <Name view={view} p={l(12)} dx={0} dy={26}>l</Name>
        <Name view={view} p={m(12)} dx={0} dy={-14}>m</Name>
      </Plane>
      <div className="duo__say geo-below" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        <p className="big">Step {s.step} of 6.</p>
        <p>{SAY[s.step - 1]}</p>
        <p>
          {stuck
            ? `${stuck} Pull one of the points.`
            : lost
              ? `But ${lost}. ${s.wide ? "" : "On the table you can see where. "}Pull one of the points until everything is on the sheet.`
              : s.step < 6
                ? "Everything that you need is on the sheet."
                : s.wide
                  ? "It goes through the common point of l and m. Now pull what you like: the orange line does not move, as long as X stays."
                  : "Nothing outside of the sheet was used. Look at the table around it to see where the orange line goes."}
        </p>
      </div>
    </>
  );
}
