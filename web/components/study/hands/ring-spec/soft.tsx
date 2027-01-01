"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { upTo } from "../ring-quotient/integers";

const GIVEN = [80, 25, 110, 50];
const [U, X0, Y0] = [2.9, 130, 340];
const px = (v: number) => X0 + v * U;
const py = (v: number) => Y0 - v * 2.3;
const f = (x: number) => 3 * x * x - 2 * x * x * x;
const show = (x: number) => (Math.abs(x) < 5e-9 ? "0.00000000" : dec(x, 8));

/** A number that is nearly 0 or nearly 1, and what the recipe 3x² − 2x³ makes of it, again and again. */
export default function Soft() {
  const [x, to] = useState(80);
  const svg = useRef<SVGSVGElement>(null);
  const put = (v: number) => to(clamp(Math.round(v), -30, 130));
  const steps = [x / 100];
  for (let i = 0; i < 4; i++) steps.push(f(steps[i]));
  const end = x === 50 ? null : steps.at(-1)! > 0.5 ? 1 : 0;
  const y = f(x / 100) * 100;
  return (
    <>
      <p>
        Pull <i>x</i> along the line, and put it into 3<i>x</i>² − 2<i>x</i>³ again and again. Or begin with
      </p>
      <Choose names={GIVEN.map((v) => dec(v / 100, v % 10 ? 2 : 1))} at={GIVEN.indexOf(x)} on={(i) => to(GIVEN[i])} label="A number to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 560 420" className="art art--square" role="group" aria-label={`The curve 3x² − 2x³. At ${x / 100} it has the height ${dec(y / 100, 3)}`}>
          <path d={`M30 ${Y0}H530`} className="axis" />
          <path d={`M${px(0)} ${py(0)}L${px(100)} ${py(100)}`} className="guide" />
          <path d={"M" + upTo(161).map((k) => k - 30).map((v) => `${px(v).toFixed(1)} ${py(100 * f(v / 100)).toFixed(1)}`).join("L")} className="hop hop-a" />
          {[0, 100].map((v) => (
            <text key={v} x={px(v)} y={Y0 + 30}>
              {v / 100}
            </text>
          ))}
          <path d={`M${px(x)} ${Y0}V${py(y)}`} className="guide" />
          <circle cx={px(x)} cy={py(y)} r={7} className="found" />
          <Grip svg={svg} x={px(x)} y={Y0} now={x / 100} min={-0.3} max={1.3} kind="a" label="The number x" move={(v) => put((v - X0) / U)} nudge={(d) => put(x + d)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          {steps.map((s, i) => (
            <p key={i} style={{ margin: 0, fontFeatureSettings: '"tnum", "lnum"' }}>
              {i ? show(s) : dec(s, 2)}
            </p>
          ))}
          <p className="big">{end === null ? "It stays in the middle for ever." : x === 0 || x === 100 ? "It is right already." : `It goes to ${end}.`}</p>
          <p>
            {end === null
              ? "One half is as far from 0 as from 1, and the recipe cannot decide."
              : x === 0 || x === 100
                ? "What is equal to its square is not changed."
                : `Near ${end} each error is about three times the square of the one before.`}
          </p>
        </div>
      </div>
    </>
  );
}
