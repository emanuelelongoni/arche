"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import "./own-wave.css";
import { factor, type Rule } from "./schemes";
import { Size } from "./size";

const RULES: { name: string; rule: Rule }[] = [
  { name: "Asks the left", rule: "left" },
  { name: "Asks both", rule: "both" },
  { name: "With the mean", rule: "mean" },
  { name: "From a parabola", rule: "parabola" },
];
const [C, R] = [200, 118];
const rad = (d: number) => (d * Math.PI) / 180;
const xy = ([re, im]: [number, number]): [number, number] => [Math.round((C + re * R) * 10) / 10, Math.round((C - im * R) * 10) / 10];
const ANGLES = Array.from({ length: 36 }, (_, i) => 5 * (i + 1));

/** The reader's own rule and wave: the factor by which one step multiplies the wave, and the curve of all factors. */
export default function OwnWave() {
  const [at, setAt] = useState(1);
  const [r, setR] = useState(0.5);
  const [t, setT] = useState(30);
  const svg = useRef<SVGSVGElement>(null);
  const rule = RULES[at].rule;
  const g = (d: number) => factor(rule, r, rad(d));
  const size = (d: number) => Math.hypot(...g(d));
  const now = size(t);
  const worst = ANGLES.reduce((a, b) => (size(b) > size(a) + 1e-12 ? b : a));
  const grows = size(worst) > 1 + 1e-9;
  const [x, y] = xy(g(t));
  const [tx, ty] = xy([Math.cos(r * rad(t)), -Math.sin(r * rad(t))]);
  const curve = Array.from({ length: 73 }, (_, i) => xy(g(5 * i)).join(" ")).join("L");
  const pull = (px: number, py: number) => {
    const d = (a: number) => {
      const [u, v] = xy(g(a));
      return (u - px) ** 2 + (v - py) ** 2;
    };
    // Along a line that is run through twice, stay on the branch where the hand is.
    setT(ANGLES.reduce((a, b) => (d(b) + 0.4 * Math.abs(b - t) < d(a) + 0.4 * Math.abs(a - t) ? b : a)));
  };
  return (
    <>
      <Choose names={RULES.map((x) => x.name)} at={at} on={setAt} label="Rules for the river" />
      <p>
        The river moves the wave by <Scrub value={r} min={0} max={1.5} step={0.1} px={16} show={(v) => dec(v, 1)} label="Columns in each step" on={(v) => setR(Math.round(v * 10) / 10)} /> columns in each step. The wave turns by <Scrub value={t} min={5} max={180} step={5} px={7} show={(v) => `${v}°`} label="Angle from column to column" on={setT} /> from one column to the next, so it has {dec(360 / t, 360 % t ? 1 : 0)} columns to a period.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 400 400" className="art art--square" role="group" aria-label="The factors of all waves, and the unit circle">
          <path className="axis" d="M12 200H388M200 12V388" style={{ opacity: 0.5 }} />
          <circle className="goal" cx={C} cy={C} r={R} />
          <path className="hop hop-b" d={`M${curve}`} style={{ strokeWidth: 2.6 }} />
          <path className="guide" d={`M${C} ${C}L${x} ${y}`} style={{ strokeWidth: 1.6 }} />
          <circle className="own-wave__point" cx={tx} cy={ty} r={7} />
          <Grip svg={svg} x={x} y={y} now={t} min={5} max={180} says={`${t} degrees, factor of size ${dec(now, 3)}`} kind="a" label="The factor of the wave" move={pull} nudge={(d) => setT(clamp(t + 5 * d, 5, 180))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">{grows ? (now > 1 + 1e-9 ? "This wave grows." : "Another wave grows.") : now < 1 - 1e-9 ? "This wave dies away, and none grows." : "This wave keeps its height, and none grows."}</p>
          <p>
            One step multiplies the height of the wave by {dec(now, 3)}, and a hundred steps by <Size v={now ** 100} />.
          </p>
          <p>
            {grows ? (
              <>
                {worst === t ? "No wave on this grid of angles grows faster." : <>The fastest one here turns by {worst}°, with the factor {dec(size(worst), 3)}.</>} The curve leaves the circle, so the rule is not stable if <i>r</i> stays {dec(r, 1)} while the grid becomes finer.
              </>
            ) : (
              "The curve stays in the circle, so the rule is stable."
            )}
          </p>
          <p>{Math.hypot(x - tx, y - ty) < 0.6 ? "The large dot lies on the ring: this wave moves as it should." : "The ring on the circle marks the true factor. The nearer the large dot is to it, the better this step."}</p>
        </div>
      </div>
    </>
  );
}
