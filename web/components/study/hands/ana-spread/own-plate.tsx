"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { Say, back, round, scale } from "../ana-ends/draw";
import { shares } from "./plate";

const GIVEN = [
  { name: "one hot side", sides: [100, 0, 0, 0] },
  { name: "two hot sides", sides: [100, 0, 100, 0] },
  { name: "all different", sides: [80, 20, 0, 60] },
  { name: "all alike", sides: [50, 50, 50, 50] },
];
const SIDE = ["above", "on the right", "below", "on the left"];
const [L, N] = [360, 24];
const X = scale(0, 1, 50, 50 + L);
const Y = scale(0, 1, 50 + L, 50);
/** What each side counts in the middle of each small square. The sides may change, these do not. */
const CELLS = Array.from({ length: N * N }, (_, k) => {
  const [i, j] = [k % N, Math.floor(k / N)];
  return { i, j, s: shares((i + 0.5) / N, (j + 0.5) / N) };
});
const heat = (s: number[], sides: number[]) => s.reduce((a, v, i) => a + v * sides[i], 0);

/** A square plate at rest whose four sides the reader keeps warm or cold. */
export default function OwnPlate() {
  const [sides, put] = useState(GIVEN[0].sides);
  const [[x, y], go] = useState([0.3, 0.7]);
  const svg = useRef<SVGSVGElement>(null);
  const s = shares(x, y);
  const middle = x === 0.5 && y === 0.5;
  const alike = sides.every((v) => v === sides[0]);
  const to = (a: number, b: number) => go([clamp(round(a, 0.05), 0.05, 0.95), clamp(round(b, 0.05), 0.05, 0.95)]);
  return (
    <>
      <p>
        Keep the sides at{" "}
        {sides.map((v, i) => (
          <span key={i}>
            <Scrub value={v} min={0} max={100} step={5} px={6} label={`The side ${SIDE[i]}, in degrees`} on={(n) => put(sides.map((o, j) => (j === i ? n : o)))} /> degrees {SIDE[i]}
            {i < 2 ? ", " : i === 2 ? " and " : "."}
          </span>
        ))}{" "}
        Then move the point.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.sides.join() === sides.join())} on={(i) => put(GIVEN[i].sides)} label="Four sides to begin with" />
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label={`The plate. At the point it is ${dec(heat(s, sides), 1)} degrees`}>
          {CELLS.map(({ i, j, s: c }) => (
            <rect key={`${i}-${j}`} x={Number(X(i / N).toFixed(1))} y={Number(Y((j + 1) / N).toFixed(1))} width={L / N} height={L / N} shapeRendering="crispEdges" fill="var(--other)" fillOpacity={(0.06 + (0.8 * heat(c, sides)) / 100).toFixed(3)} />
          ))}
          <text x={230} y={36}>{sides[0]}</text>
          <text x={432} y={236}>{sides[1]}</text>
          <text x={230} y={438}>{sides[2]}</text>
          <text x={26} y={236}>{sides[3]}</text>
          <Grip svg={svg} x={Number(X(x).toFixed(1))} y={Number(Y(y).toFixed(1))} now={x} min={0.05} max={0.95} says={`${dec(x)} from the left, ${dec(y)} from below`} kind="a" label="The point that you watch" move={(px, py) => to(back(0, 1, 50, 50 + L)(px), back(0, 1, 50 + L, 50)(py))} nudge={(d, up) => to(x + (up ? 0 : d * 0.05), y + (up ? d * 0.05 : 0))} />
        </svg>
        <Say tall="17em">
          <p className="big">{dec(heat(s, sides), 1)} degrees at your point.</p>
          <p>
            The side above counts {dec(s[0] * 100, 1)} per cent here, the right one {dec(s[1] * 100, 1)}, the one below {dec(s[2] * 100, 1)} and the left one {dec(s[3] * 100, 1)}.
          </p>
          <p>
            {alike
              ? "All sides are alike, so it does not matter how much each of them counts."
              : middle
                ? `In the middle each side counts a quarter, and so it has the mean of your four numbers.`
                : `The middle has ${dec(sides.reduce((a, b) => a + b, 0) / 4, 2)} degrees, the mean of your four numbers.`}
          </p>
          <p className="hands__acts">
            <button type="button" className="drill__link" disabled={middle} onClick={() => go([0.5, 0.5])}>
              Go to the middle
            </button>
          </p>
        </Say>
      </div>
    </>
  );
}
