"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import "./mapping.css";

const [CX, U, BASE, H] = [320, 290, 232, 92];
const X = (x: number) => CX + U * x;
const Y = (y: number) => BASE - H * y;
const FIXED = Math.SQRT1_2;

/** Two orders of choice: the hole first and then the neighbourhood of 0, or the other way round. */
export default function Tents() {
  const [first, setFirst] = useState(0);
  const [r, setR] = useState(90);
  const [n, setN] = useState(3);
  const svg = useRef<SVGSVGElement>(null);
  const R = r / 100;
  const a = first ? R * Math.SQRT1_2 : FIXED;
  const move = (v: number) => setR(clamp(Math.round(v), 5, 95));
  const inside = a < R;
  // The least upper bound of the tent on the places between −r and r.
  const top = inside ? 2 : Math.max(0, 2 - n * (a - R));
  const enough = inside ? 0 : Math.floor(1 / (a - R)) + 1;
  return (
    <>
      <p>
        Pull the end of the neighbourhood of 0, and make the tent narrower. It is the tent number <Scrub value={n} min={1} max={60} label="The number of the tent" on={setN} />, over a missing number.
      </p>
      <Choose names={["first the missing number", "first the neighbourhood"]} at={first} on={setFirst} label="What is chosen first" />
      <svg ref={svg} viewBox="0 0 640 280" className="art maps" role="group" aria-label="A neighbourhood of 0 among the fractions and a tent over a missing number">
        <rect className="wash" x={X(-R)} y={Y(1)} width={2 * U * R} height={H} />
        <path className="frame" d={`M12 ${BASE}H628`} />
        <path className="thin dash" d={`M12 ${Y(1)}H628`} />
        <path className={top >= 1 ? "walk" : "mine"} d={`M12 ${Y(Math.max(0, 2 - n * (a + 308 / U)))}H${Math.max(12, X(a - 2 / n))}L${X(Math.max(a - 2 / n, -308 / U))} ${Y(Math.max(0, 2 - n * Math.min(2 / n, a + 308 / U)))}L${X(a)} ${Y(2)}L${X(Math.min(a + 2 / n, 308 / U))} ${Y(Math.max(0, 2 - n * Math.min(2 / n, 308 / U - a)))}H628`} />
        <circle className="hole" cx={X(a)} cy={BASE} r="6" />
        <circle className="pt" cx={X(0)} cy={BASE} r="5" />
        <text x={X(0)} y={BASE + 34}>0</text>
        <text x={X(-1) - 4} y={Y(1) - 8}>1</text>
        <Grip svg={svg} x={X(R)} y={BASE} now={R} min={0.05} max={0.95} says={`up to ${dec(R)}`} kind="a" label="The end of the neighbourhood of 0" move={(p) => move(((p - CX) / U) * 100)} nudge={(d) => move(r + d)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">
          {top >= 1 ? `Between −${dec(R)} and ${dec(R)} there are fractions at which this tent is ${top > 1 ? "higher than 1" : "as near to 1 as you like"}.` : `Between −${dec(R)} and ${dec(R)} the tent stays below 1.`}
        </p>
        <p>
          {first
            ? "You name the neighbourhood, the fractions of a real interval, and then a missing number of this interval is chosen. However narrow the tents become, they stay high there."
            : inside
              ? "The missing number is known. So you can take a smaller neighbourhood that keeps a distance from it."
              : `From the tent number ${enough} on, all tents stay below 1 on this neighbourhood.`}
        </p>
      </div>
    </>
  );
}
