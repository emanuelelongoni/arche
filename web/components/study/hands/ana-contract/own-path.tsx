"use client";

import { useRef } from "react";
import { contour, frame, trace, type Vec } from "../contours";
import { Choose, Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { climb, flats, height, hill, multiplier, through } from "./best-points";
import "./maps.css";

const GIVEN = [
  { name: "past the summit", at: [-1, 1.1, 1.3] },
  { name: "in a bow", at: [1.6, -1.4, 1.6] },
  { name: "over the summit", at: [-1.2, 0, 1.2] },
];
const own = kept({ at: GIVEN[0].at, x: -1.5 });
const BOX = { x: [-3, 3] as Vec, y: [-2, 2] as Vec };
const { X, Y, P, back } = frame(BOX, 660, 440, 5, 5);
const LINES = [-2.5, -1.5, -0.5, 0.5, 1.25, 2, 2.6].map((h) => trace(contour(hill, h, BOX, 60), P));
const ENDS = [-2.5, 0, 2.5];
const WORDS = {
  highest: "This is the highest point of the path.",
  "one of two": "This is a highest point of the path. There is another one of the same height.",
  nearby: "It is the highest point nearby. But elsewhere the path is higher.",
  lowest: "It is the lowest point nearby. The map looks the same here as at a highest point.",
  neither: "But the path rises before it and after it, or falls before it and after it. So this is no highest point, not even nearby.",
};

/** The place to which the walker goes: `to`, or if the path is outside the map there, the next place inside it, first in the direction of the walk. */
const inside = (at: number[], to: number, from = to) => {
  const q = through(at);
  const ok = (s: number) => Math.abs(s) <= 2.9 && Math.abs(q.y(s)) <= 1.95;
  const way = Math.sign(to - from);
  const steps = Array.from({ length: 300 }, (_, i) => i / 50);
  const next = way && steps.map((d) => to + way * d).find(ok);
  if (typeof next === "number" && ok(next)) return next;
  return steps.flatMap((d) => [to - d, to + d]).find(ok) ?? to;
};

/** A path that the reader bends across a mountain, and a walker on it. */
export default function OwnPath() {
  const { at, x: raw } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const q = through(at);
  const all = flats(q);
  const flat = all.find((f) => Math.abs(f.x - raw) < 0.035);
  const x = flat ? flat.x : raw;
  const y = q.y(x);
  const [v, h] = [climb(q, x), height(q, x)];
  const seen = all.filter((f) => Math.abs(f.x) < 2.9 && Math.abs(q.y(f.x)) < 2);
  const summit = flat && Math.hypot(x, y) < 1e-6;
  const go = (to: number) => own.set({ x: inside(at, clamp(Math.round(to * 50) / 50, -2.9, 2.9), raw) });
  const lay = (to: number[]) => own.set({ at: to, x: inside(to, raw) });
  const bend = (i: number, to: number) => lay(at.map((o, k) => (k === i ? clamp(Math.round(to * 10) / 10, -1.9, 1.9) : o)));
  const path: Vec[] = Array.from({ length: 121 }, (_, i) => -3 + i * 0.05).map((s) => [s, q.y(s)]);
  return (
    <>
      <p>Walk along the path: drag the full point. The three rings bend the path. Or take one that leads</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.at.every((a, i) => a === at[i]))} on={(i) => lay(GIVEN[i].at)} label="A path" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 670 450" className="art art--cut" role="group" aria-label="Contour lines of a mountain, a path, and a walker on it">
          {LINES.map((d, i) => (
            <path key={i} className="land" d={d} />
          ))}
          <path className="drawn" d={`M${path.map(P).join("L")}`} />
          <path className="touch" style={{ strokeWidth: 3.5 }} d={trace(contour(hill, h, BOX, 90), P)} />
          {ENDS.map((e, i) => (
            <Grip key={e} svg={svg} x={X(e)} y={Y(at[i])} now={at[i]} kind="b" label={`The path at x = ${dec(e, 1)}`} move={(_, py) => bend(i, back(0, py)[1])} nudge={(d) => bend(i, at[i] + d / 10)} />
          ))}
          <Grip svg={svg} x={X(x)} y={Y(y)} now={Number(x.toFixed(2))} says={`x is ${dec(x)}, the height is ${dec(h)}`} kind="a" label="The walker" move={(px) => go(back(px, 0)[0])} nudge={(d) => go(raw + d / 20)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{flat ? (summit ? "You stand on the summit." : "The path touches the contour line.") : `You cross the contour line, and climb if you go to the ${v > 0 ? "right" : "left"}.`}</p>
          {flat ? (
            <>
              <p>{WORDS[flat.kind]}</p>
              <p>{summit ? "Here the ground itself is level, so Df = 0. This is a multiple of Dg too, with the factor 0." : `Written as g = y − q(x) = 0, the path has here Df = ${dec(multiplier(q, x))} · Dg.`}</p>
            </>
          ) : (
            <p>So this is not the highest point of the path. The orange line is the contour line at your feet, at the height {dec(h)}.</p>
          )}
          <p className="hands__acts">
            {seen.some((f) => f !== flat) && (
              <button
                type="button"
                className="drill__link"
                onClick={() => own.set({ x: (seen.find((f) => f.x > x + 0.04) ?? seen[0]).x })}
              >
                Go to {flat ? "another" : "a"} place where they touch
              </button>
            )}
          </p>
        </div>
      </div>
    </>
  );
}
