"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { cycle, orbit, pull, push, type State } from "./steps";

const NAMES = ["Euler", "Implicit", "With the new speed"];
const [C, S] = [200, 82];
const lines = (points: State[], s: number) => `M${points.map(([q, p]) => `${(C + clamp(q, -99, 99) * s).toFixed(1)} ${(C - clamp(p, -99, 99) * s).toFixed(1)}`).join("L")}`;

function Steps() {
  const [method, setMethod] = useState(2);
  const [h, setH] = useState(0.5);
  const [n, setN] = useState(60);
  const points = orbit(method, h, n);
  const last = points[points.length - 1];
  const energy = last[0] ** 2 + last[1] ** 2;
  const wild = method === 2 && h >= 2;
  return (
    <>
      <Choose names={NAMES} at={method} on={setMethod} label="Method" />
      <p>
        Make <Scrub value={n} min={0} max={400} step={5} px={5} label="Number of steps" on={setN} /> steps of length <i>h</i> = <Scrub value={h} min={0.05} max={2.2} step={0.05} px={8} show={(v) => dec(v)} label="Length of a step" on={(v) => setH(Math.round(v * 100) / 100)} />, from (1, 0).
      </p>
      <div className="duo">
        <svg viewBox="0 0 400 400" className="art art--square" role="img" aria-label="The calculated points">
          <defs>
            <clipPath id="own-swing-field">
              <rect x={0} y={0} width={400} height={400} />
            </clipPath>
          </defs>
          <g clipPath="url(#own-swing-field)">
            <circle className="goal" cx={C} cy={C} r={S} style={{ stroke: "var(--moss)", strokeWidth: 5 }} />
            <path className="hop hop-b" d={lines(points, S)} style={{ strokeWidth: 1.1, opacity: 0.55 }} />
            {points.map(([q, p], i) => (
              <circle key={i} cx={C + q * S} cy={C - p * S} r={3.4} style={{ fill: "var(--other)" }} />
            ))}
          </g>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">{points.length <= n ? "Out of the picture, and far beyond it." : method === 0 ? (n ? "Outwards." : "At the start.") : method === 1 ? (n ? "Inwards." : "At the start.") : wild ? "The ellipse has broken open." : "On an ellipse."}</p>
          <p>
            {method === 0
              ? `Each step multiplies q² + p² by 1 + h² = ${dec(1 + h * h, 4)}.`
              : method === 1
                ? `Each step divides q² + p² by 1 + h² = ${dec(1 + h * h, 4)}. The swing comes to rest, although nothing slows it down.`
                : wild
                  ? "The number q² + p² − hqp is still 1 at every point. But for this h that no longer keeps the points near 0, and they go off."
                  : `The number q² + p² − hqp is 1 at every point, however many steps you take. ${h === 1 ? "With h = 1 there are only six points." : h >= 1.9 ? "The ellipse is already long and thin." : ""}`}
          </p>
          {points.length > n && (
            <p>
              Now q² + p² is {energy < 0.001 ? "less than 0.001" : dec(energy, energy < 10 ? 3 : 0)}. At the beginning it was 1.
            </p>
          )}
        </div>
      </div>
    </>
  );
}

function Whole() {
  const [from, setFrom] = useState<State>([20, 0]);
  const [h, setH] = useState(0.4);
  const [gone, setGone] = useState(8);
  const svg = useRef<SVGSVGElement>(null);
  const { points, back } = cycle(from, h);
  const s = 180 / Math.max(32, ...points.map(([q, p]) => Math.max(Math.abs(q), Math.abs(p))));
  const at = points[gone % points.length];
  const put = (q: number, p: number) => {
    setFrom([clamp(Math.round(q), -30, 30) + 0, clamp(Math.round(p), -30, 30) + 0]);
    setGone(0);
  };
  const same = points.length === 1;
  return (
    <>
      <p>
        All numbers are whole, and only the amounts that are added are rounded. Pull the start to another point of the grid, and take <i>h</i> = <Scrub value={h} min={0.05} max={1.9} step={0.05} px={8} show={(v) => dec(v)} label="Length of a step" on={(v) => (setH(Math.round(v * 100) / 100), setGone(0))} />.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 400 400" className="art art--square" role="group" aria-label="The points of the cycle on the grid">
          {points.map(([q, p], i) => (
            <circle key={i} cx={C + q * s} cy={C - p * s} r={3} style={{ fill: i <= gone ? "var(--other)" : "var(--moss)" }} />
          ))}
          <circle cx={C + at[0] * s} cy={C - at[1] * s} r={7} style={{ fill: "var(--ink)" }} />
          <Grip svg={svg} x={C + from[0] * s} y={C - from[1] * s} now={from[0]} min={-30} max={30} says={`${dec(from[0], 0)} and ${dec(from[1], 0)}`} kind="a" label="The start" move={(x, y) => put((x - C) / s, (C - y) / s)} nudge={(d, u) => (u ? put(from[0], from[1] + d) : put(from[0] + d, from[1]))} />
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "10.5em" } as React.CSSProperties}>
            <p className="big">{!back ? "Not back after 20 000 steps." : same ? "This point does not move at all." : `Back at the start after ${points.length} steps.`}</p>
            <p>
              {same
                ? "Both amounts are rounded to 0. A cycle of length 1 is a cycle too."
                : `You are at (${dec(at[0], 0)}, ${dec(at[1], 0)}), ${gone} ${gone === 1 ? "step" : "steps"} from the start. One step forward leads to (${push(at, h).map((v) => dec(v, 0)).join(", ")}), and one step back to (${pull(at, h).map((v) => dec(v, 0)).join(", ")}).`}
            </p>
          </div>
          <p className="hands__acts">
            <button type="button" className="drill__link" onClick={() => setGone((gone + points.length - 1) % points.length)}>
              One step back
            </button>
            <button type="button" className="drill__link" onClick={() => setGone((gone + 1) % points.length)}>
              One step forward
            </button>
          </p>
        </div>
      </div>
    </>
  );
}

/** The swing in steps: three methods (`steps`), and whole numbers that come back exactly (`whole`). */
export default function OwnSwing({ show = "steps" }: { show?: "steps" | "whole" }) {
  return show === "steps" ? <Steps /> : <Whole />;
}
