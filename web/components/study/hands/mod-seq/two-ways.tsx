"use client";

import { useRef, useState } from "react";
import { Choose, Grip, signed } from "../kit";
import { clamp } from "../numbers";
import { upTo } from "../ring-quotient/integers";

const KINDS = ["a line through (0, 0)", "a line beside it", "a curve"];
const [X0, Y0, UX, UY] = [250, 200, 70, 16];
const px = (x: number) => X0 + x * UX;
const py = (y: number) => Y0 - y * UY;

/** Two ways to pick one point on each vertical line. If both are sections, their difference is a linear map. */
export default function TwoWays() {
  const [{ s, t, kind }, set] = useState({ s: 1, t: 4, kind: 0 });
  const svg = useRef<SVGSVGElement>(null);
  const second = (x: number) => (kind === 2 ? t * x * x : t * x + (kind === 1 ? 2 : 0));
  const good = kind === 0 || (kind === 2 && !t);
  const path = `M${upTo(61).map((i) => [px(i / 10 - 3), py(second(i / 10 - 3))].join(" ")).join("L")}`;
  const cut = (y: number) => clamp(Math.round(y), -4, 4);
  const line = `${t - s === 1 ? "" : t - s === -1 ? "−" : signed(t - s)}x`;
  const lift = kind === 1 ? 2 : 0;
  return (
    <>
      <p>The dotted lines are the classes. The dark line picks one point on each. Pull it, and pull the other one too. The other one is</p>
      <Choose names={KINDS} at={kind} on={(i) => set({ s, t, kind: i })} label="The second way to pick" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 500 400" className="art art--square" role="group" aria-label="Two ways to pick a point on each vertical line">
          <path d={`M20 ${Y0}H480M${X0} 10V390`} className="axis" />
          {upTo(7).map((i) => (
            <path key={i} d={`M${px(i - 3)} 10V390`} className="guide" />
          ))}
          <svg x={0} y={5} width={500} height={390} viewBox="0 5 500 390">
            <path d={`M${px(-3)} ${py(-3 * s)}L${px(3)} ${py(3 * s)}`} className="hop hop-a" />
            <path d={path} className="hop hop-b" />
            {good && [1, 2, 3].map((x) => s !== t && <path key={x} d={`M${px(x)} ${py(s * x)}V${py(second(x))}`} className="goal" />)}
          </svg>
          <Grip svg={svg} x={px(1)} y={py(s)} now={s} min={-4} max={4} kind="a" label="The first way, over 1" move={(_, y) => set({ s: cut((Y0 - y) / UY), t, kind })} nudge={(d) => set({ s: cut(s + d), t, kind })} />
          <Grip svg={svg} x={px(1)} y={py(t + lift)} now={t + lift} min={lift - 4} max={lift + 4} kind="b" label="The second way, over 1" move={(_, y) => set({ s, t: cut((Y0 - y) / UY - lift), kind })} nudge={(d) => set({ s, t: cut(t + d), kind })} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p>
            Over 1 the first picks (1, {signed(s)}), and the second (1, {signed(t + lift)}).
          </p>
          {good ? (
            <>
              <p className="big">{s === t ? "The two are the same." : "Both are sections."}</p>
              <p>{s === t ? "Their difference is the map 0." : `Over x they differ by (0, ${line}). So the difference is the linear map h(x) = ${line}.`}</p>
            </>
          ) : (
            <>
              <p className="big">The second is no section.</p>
              <p>
                It does pick one point on each line. But (1, {signed(t + lift)}) + (1, {signed(t + lift)}) = (2, {signed(2 * (t + lift))}), and over 2 it picks (2, {signed(second(2))}). Sums do not go to sums.
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
