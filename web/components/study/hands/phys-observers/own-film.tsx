"use client";

import { useRef, useState } from "react";
import { Choose, Scrub } from "../kit";
import { Board, n1 } from "../ana-plane/parts";
import { ROUNDS, joined } from "./falls";
import { digits } from "./units";
import "./observers.css";

/** The first four rounds of a film, and the first four of a slower camera, each measured by its own first round. */
export default function OwnFilm() {
  const [{ i, x, k }, set] = useState({ i: 0, x: 1, k: 2 });
  const box = useRef<SVGSVGElement>(null);
  const whole = (n: number) => ROUNDS[i].whole(n, x);
  const [old, slow] = [joined(whole, 1), joined(whole, k)];
  const same = old.every((d, j) => Math.abs(d - slow[j]) < 1e-9 * d);
  const s = 150 / Math.max(old[3], 1.2);
  const bars = (d: number[], at: number, kind: string) => d.map((v, j) => <rect key={`${at} ${j}`} className={`obs-bar ${kind}`} x={at + j * 46} y={n1(250 - Math.min(v * s, 240))} width={40} height={n1(Math.min(v * s, 240))} />);
  return (
    <>
      <p>Your own film. The bars are the ways in the first four rounds. On the left for your camera, on the right for a slower one, whose rounds last longer.</p>
      <Choose names={ROUNDS.map((r) => r.name)} at={i} on={(n) => set((o) => ({ ...o, i: n }))} label="How the way grows" />
      <Board h={290} box={box} label={`Your camera: ${old.map(digits).join(", ")}. The slower one: ${slow.map(digits).join(", ")}`}>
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
          {old.map(digits).join(", ")} and {slow.map(digits).join(", ")}.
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
              ? "Here the principle itself is false. The paper reaches its final speed, and the slower camera sees this in an earlier round."
              : "The broken lines show where the bars should end. If this were the law, it would hold for your camera only."}
        </p>
      </div>
    </>
  );
}
