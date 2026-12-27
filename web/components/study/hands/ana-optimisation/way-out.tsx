"use client";

import { frame, type Vec } from "../contours";
import { Choose, Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { country, wall } from "./lands";
import "../ana-contract/maps.css";

const GIVEN = [1, 3, 10, 60];
const own = kept({ y: 3, least: wall(3).height });
const { X, Y, P } = frame({ x: [0.5, 3], y: [-0.3, 3.4] }, 700, 340, 10, 5);

/** The ground of the country along a line y = constant that the reader chooses: the wall on the right of x = 1. */
export default function WayOut() {
  const { y, least } = own.use();
  const cross = (to: number) => own.set({ y: to, least: Math.min(own.now().least, wall(to).height) });
  const w = wall(y);
  const n = 700;
  const cut: Vec[] = Array.from({ length: n + 1 }, (_, i) => 0.5 + (i * 2.5) / n).map((x) => [x, country(x, y)]);
  return (
    <>
      <p>
        Cross the line <i>x</i> = 1 at <i>y</i> = <Scrub value={y} min={1} max={99} label="Where you cross" px={8} on={cross} />. The picture shows a cut through the ground there, with the hollow on the left. How low can you make the wall?
      </p>
      <Choose names={GIVEN.map((g) => `y = ${g}`)} at={GIVEN.indexOf(y)} on={(i) => cross(GIVEN[i])} label="A place to cross" />
      <svg viewBox="0 0 720 350" className="art art--cut" role="img" aria-label={`The ground along y = ${y}. The highest place on the right of x = 1 has the height ${dec(w.height, 3)}`}>
        <path className="ground" d={`M${cut.map(P).join("L")}V900H${X(0.5)}Z`} />
        <path className="goal" strokeDasharray="7 6" d={`M${P([0.5, 1])}L${P([3, 1])}`} />
        <path className="guide" d={`M${P([1, -0.3])}L${P([1, 3.4])}`} />
        <circle className="dot-b" cx={X(w.x)} cy={Y(w.height)} r={8} />
        <text x={X(1) - 32} y={336}>
          x = 1
        </text>
        <text x={X(2.75)} y={Y(1) - 12}>
          height 1
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.5em" } as React.CSSProperties}>
        <p className="big">Here the wall has the height {dec(w.height, 3)}.</p>
        <p>
          It stands {dec(w.x - 1, 3)} to the right of the line. {y === 99 ? "Farther out than this the picture does not go, but the country does, and the wall there is lower still." : least < w.height - 1e-9 ? `You have found one of ${dec(least, 3)}.` : "This is the lowest that you have found so far."} It is never as low as 1.
        </p>
      </div>
    </>
  );
}
