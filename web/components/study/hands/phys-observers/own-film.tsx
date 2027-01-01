"use client";

import { useRef, useState } from "react";
import { Choose, Scrub } from "../kit";
import { Board, n1 } from "../ana-plane/parts";
import { ROUNDS, joined } from "./falls";
import { digits } from "./units";
import "./observers.css";

/** A whole number as it is, any other one rounded. */
const told = (v: number) => (Math.abs(v - Math.round(v)) < 1e-9 ? String(Math.round(v)) : digits(v));

/** How high a bar may be. */
const TOP = 215;

/** The first four rounds of a film, and the first four of a slower camera, each measured by its own first round. */
export default function OwnFilm() {
  const [{ i, x, k }, set] = useState({ i: 0, x: 1, k: 2 });
  const box = useRef<SVGSVGElement>(null);
  const whole = (n: number) => ROUNDS[i].whole(n, x);
  const [old, slow] = [joined(whole, 1), joined(whole, k)];
  const same = old.every((d, j) => Math.abs(d - slow[j]) < 1e-9 * d);
  // One scale for both cameras. It follows the longest bar, but the reader's own bars keep a height that can be seen; what is then too long is cut and marked.
  const most = Math.max(old[3], 1.2);
  const s = Math.max(55 / most, Math.min(150 / most, TOP / slow[3]));
  const cut = slow.some((v) => v * s > TOP + 1e-9);
  const bars = (d: number[], at: number, kind: string) => 
    d.map((v, j) => {
      const h = n1(Math.min(v * s, TOP));
      const x = at + j * 46;
      return (
        <g key={`${at} ${j}`}>
          {v * s > TOP + 1e-9 ? (
            <>
              <rect className={`obs-bar ${kind}`} x={x} y={62} width={40} height={188} />
              <rect className={`obs-bar ${kind}`} x={x} y={35} width={40} height={17} />
            </>
          ) : (
            <rect className={`obs-bar ${kind}`} x={x} y={n1(250 - h)} width={40} height={h} />
          )}
          <text className="obs-small" x={x + 20} y={n1(244 - h)}>
            {told(v)}
          </text>
        </g>
      );
    });
  return (
    <>
      <p>Your own film. The bars are the ways in the first four rounds. On the left for your camera, on the right for a slower one, whose rounds last longer.</p>
      <Choose names={ROUNDS.map((r) => r.name)} at={i} on={(n) => set((o) => ({ ...o, i: n }))} label="How the way grows" />
      <Board h={290} box={box} label={`Your camera: ${old.map(told).join(", ")}. The slower one: ${slow.map(told).join(", ")}`}>
        {bars(old, 28, "")}
        {bars(slow, 252, "obs-bar--b")}
        {!same && old.map((v, j) => <path key={j} className="pl-line pl-line--dash" d={`M${252 + j * 46} ${n1(250 - v * s)}h40`} />)}
        <path className="pl-axes" d="M20 250H214M244 250H438" />
        <text x={117} y={276}>your camera</text>
        <text x={341} y={276}>the slower camera</text>
      </Board>
      <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
        <p>
          {i === 0 && (
            <>
              In each round <Scrub value={x} min={0} max={4} step={0.5} label="How much more in each round" on={(v) => set((o) => ({ ...o, x: v }))} /> more than in the one before.{" "}
            </>
          )}
          A round of the slower camera is <Scrub value={k} min={2} max={6} px={20} label="How many rounds are joined to one" on={(v) => set((o) => ({ ...o, k: v }))} /> of yours. Each camera takes its first round as the unit:
        </p>
        <p>
          {old.map(told).join(", ")} and {slow.map(told).join(", ")}.
        </p>
        <p className="big">{same ? "Nobody can tell the cameras apart." : "The film betrays the camera."}</p>
        <p>
          {same
            ? i === 0
              ? x === 0
                ? "A steady motion has no time of its own either. There is one other number that passes."
                : "These are the odd numbers. Change the 2 a little, and they fail."
              : "It passes too, though these are not the odd numbers. With the camera you can exclude laws, but this one stays."
            : i === 3
              ? "Here the principle itself is false. The paper comes near to a final speed, and the film of the slower camera shows this in an earlier round."
              : "The broken lines show where the bars should end. If this were the law, it would hold for your camera only."}
          {cut && " A bar with a gap is cut short: the drawing has no room for its true length."}
        </p>
      </div>
    </>
  );
}
