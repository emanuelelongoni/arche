"use client";

import { useRef } from "react";
import { frame, type Vec } from "../contours";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { garden } from "./best-points";
import "./maps.css";

const GIVEN: { name: string; w: Vec }[] = [
  { name: "the well above", w: [3, 1] },
  { name: "behind the corner", w: [3.2, 3.6] },
  { name: "in the garden", w: [1, 1.2] },
  { name: "on the fence", w: [2, 0.8] },
];
/** The well on the fence belongs to the fence at its first place, so choosing it puts the fence back. */
const ON = 3;
const own = kept({ w: GIVEN[0].w, t: 0 });
const { X, Y, back } = frame({ x: [-0.4, 4.2], y: [-0.4, 4.2] }, 450, 450, 5, 5);

/** The garden of the text with a well that the reader moves, the nearest point, and the price of each fence. */
export default function OwnGarden() {
  const { w, t } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const [old, now] = [garden(w), garden(w, t)];
  const [l1, l2] = old.prices;
  const [first, second] = now.prices.map((l) => l > 0);
  const put = (x: number, y: number) => own.set({ w: [clamp(Math.round(x * 10) / 10, 0, 4), clamp(Math.round(y * 10) / 10, 0, 4)] });
  const saved = old.least - now.least;
  return (
    <>
      <p>
        Drag the well. The first fence stands at <i>x</i> = 2 + <Scrub value={t} min={0} max={1} step={0.1} px={16} show={(v) => dec(v, 1)} label="How far the first fence is moved" on={(v) => own.set({ t: Math.round(v * 10) / 10 })} />, and you can move it too.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g, i) => g.w[0] === w[0] && g.w[1] === w[1] && (i !== ON || t === 0))} on={(i) => own.set(i === ON ? { w: GIVEN[i].w, t: 0 } : { w: GIVEN[i].w })} label="A place for the well" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square art--cut" role="group" aria-label="A garden with two fences, a well, and the point of the garden that is nearest to the well">
          <rect className="meadow" x={-10} y={Y(2)} width={X(2 + t) + 10} height={460} />
          <path className="fence" data-on={now.prices[0] > 0 || undefined} d={`M${X(2 + t)} ${Y(2)}V470`} />
          <path className="fence" data-on={now.prices[1] > 0 || undefined} d={`M-10 ${Y(2)}H${X(2 + t)}`} />
          {t > 0 && <path className="guide" d={`M${X(2)} ${Y(2)}V470`} />}
          <path className="touch" d={`M${X(w[0])} ${Y(w[1])}L${X(now.at[0])} ${Y(now.at[1])}`} />
          <circle className="spot" cx={X(now.at[0])} cy={Y(now.at[1])} r={8} />
          <Grip svg={svg} x={X(w[0])} y={Y(w[1])} now={w[0]} says={`${dec(w[0], 1)} and ${dec(w[1], 1)}`} kind="b" label="The well" move={(px, py) => put(...back(px, py))} nudge={(d, up) => put(w[0] + (up ? 0 : d / 10), w[1] + (up ? d / 10 : 0))} />
          <text x={X(0.8)} y={Y(0.2)}>
            garden
          </text>
          <text x={X(0.8)} y={Y(2) - 14}>
            second fence
          </text>
          <text x={X(2 + t) + 12} y={Y(0.2)} className="start">
            first fence
          </text>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p className="big">
            {first && second ? "Both fences hold you back." : first ? "The first fence holds you back." : second ? "The second fence holds you back." : "No fence holds you back."}
          </p>
          <p>
            With the fence at <i>x</i> = 2 the prices are λ₁ = {dec(l1, 1)} and λ₂ = {dec(l2, 1)}, and the least value of <i>f</i> is {dec(old.least)}.
          </p>
          {!l1 && !l2 ? (
            <p>{old.touches[0] || old.touches[1] ? `${t ? "With the fence at its first place, the" : "The"} nearest point lies at a fence, but does not press against it. The price is 0, although the fence is touched.` : `${t ? "With the fence at its first place, the" : "The"} nearest point is the well itself. There Df = 0, and the prices are 0.`}</p>
          ) : (
            <p>
              The balance at the nearest point{t ? " of the first garden" : ""}: Df = ({dec(-l1, 1)}, {dec(-l2, 1)}), and the fences push with {dec(l1, 1)} and {dec(l2, 1)}.
            </p>
          )}
          <p>
            {t === 0
              ? l1 > 0
                ? "Now move the first fence, and see whether the price keeps its word."
                : "Moving the first fence outwards would bring nothing. Its price is 0."
              : l1 > 0
                ? `Moved by ${dec(t, 1)}, it lets the least value go down by ${dec(saved)}. The price has promised at most ${dec(l1, 1)} · ${dec(t, 1)} = ${dec(l1 * t)}.`
                : `The first fence was moved by ${dec(t, 1)}, and the least value has not changed.`}
          </p>
        </div>
      </div>
    </>
  );
}
