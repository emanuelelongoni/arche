"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { dec } from "../numbers";
import { Arrow, Axes, Board, plane } from "../ana-plane/parts";
import { same, type Pair } from "../ana-plane/two";
import { about, at, bar, degrees, long, plus, times } from "./steps";

const GIVEN: { name: string; a: Pair; b: Pair }[] = [
  { name: "twice as wide", a: [1.5, 0], b: [0.5, 0] },
  { name: "times 1 + i", a: [1, 1], b: [0, 0] },
  { name: "the reflection", a: [0, 0], b: [1, 0] },
  { name: "pressed flat", a: [1, 0], b: [0, 1] },
];

/** A linear map of the plane as ah + bh̄: one arrow runs with the step h, the other against it. */
export default function TwoArrows() {
  const [{ a, b, angle }, set] = useState({ a: GIVEN[0].a, b: GIVEN[0].b, angle: 30 });
  const box = useRef<SVGSVGElement>(null);
  const h = at(angle);
  const [first, second] = [times(a, h), times(b, bar(h))];
  const end = plus(first, second);
  const [la, lb] = [long(a), long(b)];
  const [most, least] = [la + lb, Math.abs(la - lb)];
  const p = plane(230, 200, 165 / Math.max(1.3, most));
  const turn = (d: number) => set((s) => ({ ...s, angle: (Math.round(d) + 360) % 360 }));
  const [x, y] = p.at(h);
  const round = (r: Pair, s: Pair) => `${p.path(Array.from({ length: 72 }, (_, i) => plus(times(r, at(i * 5)), times(s, bar(at(i * 5))))))}Z`;
  const now = long(end);
  // The step moves by whole degrees, and by five with the keys. So the greatest and the least length may lie up to two and a half degrees beside it.
  const apart = Math.abs(((((degrees(first) - degrees(second)) % 360) + 540) % 360) - 180);
  const part = (name: string, z: Pair, on: (z: Pair) => void) => (
    <>
      <i>{name}</i> = <Scrub value={z[0]} min={-2} max={2} step={0.5} px={16} label={`The real part of ${name}`} on={(v) => on([v, z[1]])} /> + <Scrub value={z[1]} min={-2} max={2} step={0.5} px={16} label={`The imaginary part of ${name}`} on={(v) => on([z[0], v])} /> <i>i</i>
    </>
  );
  return (
    <>
      <p>Your own map, from its two numbers. Lead the step h round the thin circle.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same([...g.a, ...g.b], [...a, ...b]))} on={(i) => set((s) => ({ ...s, a: GIVEN[i].a, b: GIVEN[i].b }))} label="A map to begin with" />
      <div className="duo">
        <Board box={box} label={`The circle of all steps of length 1 and its image. The step at ${angle} degrees gets the length ${dec(now)}`} over={<Grip svg={box} x={x} y={y} now={angle} min={0} max={359} says={`${angle} degrees`} kind="a" label="The step h" move={(u, v) => turn((Math.atan2(200 - v, u - 230) * 180) / Math.PI)} nudge={(d) => turn(angle + 5 * d)} />}>
          <Axes p={p} />
          <path className="pl-line" d={round([1, 0], [0, 0])} />
          <path className="pl-fill" d={round(a, b)} />
          <Arrow p={p} to={first} />
          <Arrow p={p} from={first} to={end} kind="b" />
          <circle cx={p.at(end)[0]} cy={p.at(end)[1]} r={6} className="found" />
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p>
            {part("a", a, (z) => set((s) => ({ ...s, a: z })))}
            <br />
            {part("b", b, (z) => set((s) => ({ ...s, b: z })))}
          </p>
          <p className="big">
            The step at {angle}° becomes an arrow of length {about(now)}.
          </p>
          <p>
            {most === 0
              ? "Both numbers are 0, and everything goes to 0."
              : lb === 0
                ? `The second arrow is missing. Every step is stretched by ${about(la)} and turned by ${about(degrees(a), 0)}°. This is the map that multiplies by a.`
                : la === 0
                  ? "The first arrow is missing. Every step gets the same length, but each is turned by an angle of its own. Lead h to the left, and the image runs to the right."
                  : apart < 5.001
                    ? `Now both arrows point ${apart < 1e-6 ? "" : "nearly "}the same way. No step gets longer than ${about(most)}. Go on by 90°.`
                    : 180 - apart < 5.001
                      ? least === 0
                        ? `Now the arrows ${180 - apart < 1e-6 ? "" : "nearly "}cancel. They are equally long, so the ellipse is pressed flat to a segment.`
                        : `Now the arrows ${180 - apart < 1e-6 ? "" : "nearly "}point against each other. No step gets shorter than ${about(least)}.`
                      : `The green arrow runs with h, the brown one against it. So the lengths lie between ${about(least)} and ${about(most)}. Find both ends.`}
          </p>
        </div>
      </div>
    </>
  );
}
