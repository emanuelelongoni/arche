"use client";

import { useRef, useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { Board, n1 } from "../ana-plane/parts";
import { stacked } from "./collisions";
import "./observers.css";

const GIVEN = [
  { name: "a tennis ball on a basketball", k: 10, a: 1, e: 1 },
  { name: "with the losses of real balls", k: 10, a: 0.75, e: 0.8 },
  { name: "three times as heavy", k: 3, a: 1, e: 1 },
  { name: "a lump of clay on top", k: 10, a: 0.75, e: 0 },
];
const FLOOR = 300;

/** Two balls that fall together. The reader chooses their masses and what is lost. */
export default function Tower() {
  const [own, set] = useState({ k: 10, a: 1, e: 1 });
  const { k, a, e } = own;
  const box = useRef<SVGSVGElement>(null);
  const { up, low } = stacked(k, a, e);
  const [high, big] = [up * up, low > 0 ? low * low : 0];
  const Y = (h: number) => n1(FLOOR - h * 29);
  const r = n1(Math.min(24, 6 * Math.cbrt(k)));
  const tie = Math.abs(up - low) < 1e-9;
  return (
    <>
      <p>Your own two balls. On the left before they are let go, on the right as high as they come.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.k === k && g.a === a && g.e === e)} on={(i) => set({ k: GIVEN[i].k, a: GIVEN[i].a, e: GIVEN[i].e })} label="Two balls to begin with" />
      <div className="duo">
        <Board h={330} box={box} label={`The small ball rises to ${dec(high, 1)} times the height of the fall, the big one to ${dec(big, 1)} times`}>
          {Array.from({ length: 10 }, (_, h) => (
            <g key={h}>
              <path className={h ? "obs-level" : "pl-axes"} d={`M44 ${Y(h)}H440`} />
              <text x={24} y={Y(h) + 5}>
                {h}
              </text>
            </g>
          ))}
          <circle className="dot-a" cx={130} cy={Y(1) - r} r={r} />
          <circle className="dot-b" cx={130} cy={Y(1) - 2 * r - 6} r={6} />
          <path className="pl-line pl-line--dash" d={`M280 ${FLOOR}V${Y(big)}M360 ${FLOOR}V${Y(high)}`} />
          <circle className="dot-a" cx={280} cy={Y(big) - r} r={r} />
          <circle className="dot-b" cx={360} cy={Y(high) - 6} r={6} />
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p>
            The lower ball is <Scrub value={k} min={3} max={100} px={5} label="How many times as heavy the lower ball is" on={(v) => set((s) => ({ ...s, k: v }))} /> times as heavy. The floor gives it back <Scrub value={a} min={0.5} max={1} step={0.05} label="Part of the speed after the floor" show={(v) => dec(v)} on={(v) => set((s) => ({ ...s, a: Math.round(v * 20) / 20 }))} /> of its speed. Between the balls{" "}
            <Scrub value={e} min={0} max={1} step={0.05} label="Part of the relative velocity after the collision" show={(v) => dec(v)} on={(v) => set((s) => ({ ...s, e: Math.round(v * 20) / 20 }))} /> of the relative velocity comes back.
          </p>
          <p className="big">
            The small ball flies {dec(high, 1)} times as high.
          </p>
          <p>
            {tie
              ? "They go up together. Nothing is thrown, for the throw is in the relative velocity that comes back."
              : low > 1e-9
                ? `The big ball still rises to ${dec(big)} of its height. ${a === 1 && e === 1 ? "Make it heavier: you come near to 9, and never there." : "Compare this with the case in which nothing is lost."}`
                : low < -1e-9
                  ? "The big ball gave so much that it is pressed back to the floor."
                  : "The big ball stops dead. The small one has all the energy of both."}
          </p>
        </div>
      </div>
    </>
  );
}
