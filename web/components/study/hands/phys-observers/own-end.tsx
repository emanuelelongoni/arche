"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp } from "../numbers";
import { Board, n1 } from "../ana-plane/parts";
import { num } from "../ana-plane/two";
import { loss, missing, tidy, type End } from "./collisions";

const GIVEN: { name: string; end: End }[] = [
  { name: "both turn back", end: { m: 3, v: [-1, 1] } },
  { name: "they stick together", end: { m: 3, v: [0.5, 0.5] } },
  { name: "nothing is lost", end: { m: 3, v: [0, 2] } },
  { name: "a piece has gone", end: { m: 2, v: [0.5, 1] } },
];
const [X, Y] = [(b: number) => n1(230 + b * 95), (l: number) => n1(130 - l * 11)];

/** An ending that the reader invents for a collision, and the loss of energy that each boat finds for it. */
export default function OwnEnd() {
  const [{ end, b }, set] = useState({ end: GIVEN[0].end, b: 0 });
  const box = useRef<SVGSVGElement>(null);
  const { momentum, mass } = missing(end);
  const here = loss(end, b);
  const all = !momentum && !mass;
  const steer = (v: number) => set((s) => ({ ...s, b: tidy(v, 0.25, -2, 2) }));
  const put = (i: number, v: number) => set((s) => ({ ...s, end: { ...s.end, v: s.end.v.map((x, j) => (j === i ? v : x)) as [number, number] } }));
  return (
    <>
      <p>The masses 3 and 1 come with the velocities 1 and −1. Invent what they do afterwards. The curve shows how much energy is lost, for every boat.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.end.m === end.m && g.end.v.join() === end.v.join())} on={(i) => set((s) => ({ ...s, end: GIVEN[i].end }))} label="An ending to begin with" />
      <div className="duo">
        <Board
          h={290}
          box={box}
          label={`The lost energy for boats with velocities from −2 to 2. From yours it is ${num(here)}`}
          over={<Grip svg={box} x={X(b)} y={clamp(Y(here), 14, 262)} now={b} min={-2} max={2} says={`velocity ${num(b)}, loss ${num(here)}`} kind="b" label="Velocity of your boat" move={(x) => steer((x - 230) / 95)} nudge={(d) => steer(b + d / 4)} />}
        >
          <path className="pl-axes" d={`M20 ${Y(0)}H440M230 0V264`} />
          <path className="pl-line pl-line--a" d={`M${Array.from({ length: 41 }, (_, i) => -2 + i / 10).map((u) => `${X(u)} ${Y(loss(end, u))}`).join("L")}`} />
          {[-2, -1, 1, 2].map((u) => (
            <text key={u} x={X(u)} y={Y(0) + 18}>
              {num(u)}
            </text>
          ))}
          <text x={230} y={282}>velocity of the boat</text>
          <text x={286} y={18}>lost energy</text>
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p>
            Afterwards the first has the mass <Scrub value={end.m} min={1} max={4} px={24} label="Mass of the first body afterwards" on={(m) => set((s) => ({ ...s, end: { ...s.end, m } }))} /> and the velocity{" "}
            <Scrub value={end.v[0]} min={-2} max={2} step={0.5} label="Velocity of the first body afterwards" show={num} on={(v) => put(0, v)} />, the second the mass 1 and the velocity{" "}
            <Scrub value={end.v[1]} min={-2} max={3} step={0.5} label="Velocity of the second body afterwards" show={num} on={(v) => put(1, v)} />.
          </p>
          <p>
            Lost, from the bank: {num(loss(end, 0))}. From your boat, with the velocity {num(b)}: {num(here)}.
          </p>
          <p className="big">{all ? "All boats find the same loss." : "The boats do not agree."}</p>
          <p>
            {all
              ? `Mass and momentum are the same as before: 4 and 2. ${here < 0 ? "But energy has been gained. Such an ending needs a spring or some powder between them." : here > 0 ? "The loss has become warmth, and everybody finds the same warmth." : "And nothing is lost."}`
              : mass
                ? `The total mass was 4 and is now ${num(4 - mass)}. So the square of the velocity of the boat stays in the loss, and the curve is bent.`
                : `The momentum was 2 and is now ${num(2 - momentum)}. So the line is slanted. ${loss(end, 0) === 0 ? "From the bank nothing seems to be lost, and still such a collision cannot be." : "A cup of tea would be warmer for one sailor than for another."}`}
          </p>
        </div>
      </div>
    </>
  );
}
