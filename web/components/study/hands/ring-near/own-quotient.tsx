"use client";

import { useRef } from "react";
import { Choose, Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { Say } from "../ring-shared/parts";
import { RINGS, element, nearest } from "./lattice";
import "../ring-circle/circle.css";

/** `x` to the right, and `s` in heights of a row of the ring. */
type At = { x: number; s: number };
/** The quotient z in each ring. */
const own = kept<Record<string, At>>({ five: { x: 0.35, s: 0.45 }, nineteen: { x: 0.25, s: 0.5 } });
const GIVEN: Record<string, (At & { name: string })[]> = {
  five: [
    { name: "between the discs", x: 0.35, s: 0.45 },
    { name: "in a disc", x: 0.4, s: 0.25 },
    { name: "farthest away", x: 0.5, s: 0.5 },
  ],
  nineteen: [
    { name: "½θ, from the text", x: 0.25, s: 0.5 },
    { name: "in a disc", x: 0.4, s: 0.25 },
    { name: "another gap", x: 0.6, s: -0.475 },
  ],
};
const S = 62;
const [W, H] = [340, 400];
const X = (x: number) => W / 2 + x * S;
const Y = (y: number) => H / 2 - y * S;
const round = (v: number, step: number) => Math.round(v / step) * step;

/** A quotient of two numbers of a ring. If it is not near a number of the ring, its double is. */
export default function OwnQuotient({ ring = "five" }: { ring?: "five" | "nineteen" }) {
  const { x: right, s } = own.use()[ring];
  const svg = useRef<SVGSVGElement>(null);
  const r = RINGS[ring];
  const five = ring === "five";
  const z = { x: right, y: s * r.w[1] };
  const put = (x: number, t: number) => own.set({ [ring]: { x: Number(clamp(round(x, 0.05), -1, 1).toFixed(2)), s: Number(clamp(round(t, 0.025), -0.5, 0.5).toFixed(3)) } });
  const [one, two] = [nearest(r, z.x, z.y), nearest(r, 2 * z.x, 2 * z.y)];
  const near = one.far < 1 - 1e-9;
  const grid = [-2, -1, 0, 1, 2].flatMap((b) => [-4, -3, -2, -1, 0, 1, 2, 3, 4].map((a) => [a + b * r.w[0], b * r.w[1]])).filter(([x, y]) => Math.abs(x) < 3.8 && Math.abs(y) < 4.3);
  const g = element((near ? one : two).a, (near ? one : two).b, r.text);
  const spot = (p: { a: number; b: number }) => [X(p.a + p.b * r.w[0]), Y(p.b * r.w[1])];
  const goal = spot(near ? one : two);
  const from = near ? [X(z.x), Y(z.y)] : [X(2 * z.x), Y(2 * z.y)];
  const [b, a, q] = five ? ["β", "α", "γ"] : ["b", "a", near ? "q" : "δ"];
  return (
    <>
      <p>
        Pull the quotient <i>z</i> = <i>{b}</i> : <i>{a}</i>. Round each number of the ring lies a disc of radius 1.
      </p>
      <Choose names={GIVEN[ring].map((o) => o.name)} at={GIVEN[ring].findIndex((o) => o.x === right && o.s === s)} on={(i) => put(GIVEN[ring][i].x, GIVEN[ring][i].s)} label="A quotient to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square" style={{ maxWidth: 400, overflow: "hidden", margin: "0 auto" }} role="group" aria-label={`z lies ${right} to the right and ${s} rows up`}>
          {grid.map(([x, y]) => (
            <circle key={`${x} ${y}`} cx={X(x)} cy={Y(y)} r={S} fill="var(--moss)" fillOpacity={0.16} />
          ))}
          {grid.map(([x, y]) => (
            <circle key={`${x} ${y}`} cx={X(x)} cy={Y(y)} r={4} className="bar" />
          ))}
          <path d={`M${from.join(" ")}L${goal.join(" ")}`} className={near ? "chord-a" : "chord-b"} style={{ strokeWidth: 4 }} />
          {!near && <path d={`M${X(z.x)} ${Y(z.y)}L${from.join(" ")}`} className="chord-own" />}
          {!near && <circle cx={from[0]} cy={from[1]} r={8} className="dot-b" />}
          {!near && (
            <text x={from[0] + (from[0] > W - 45 ? -24 : 24)} y={from[1] + 6} className="cap">
              2z
            </text>
          )}
          <Grip svg={svg} x={X(z.x)} y={Y(z.y)} now={right} min={-1} max={1} says={`${right} to the right, ${s} rows up`} kind="a" label="The quotient z" move={(x, y) => put((x - W / 2) / S, (H / 2 - y) / S / r.w[1])} nudge={(d, up) => put(right + (up ? 0 : d * 0.05), s + (up ? d * 0.025 : 0))} />
          <text x={X(z.x) - 20} y={Y(z.y) + 6} className="cap">
            z
          </text>
        </svg>
        <Say high="13em">
          <p className="big">{near ? "z lies in a disc." : "z lies in no disc. But 2z does."}</p>
          <p>
            {!near && <>From z to the nearest number of the ring it is {dec(one.far, 3)}. </>}
            From {near ? "z" : "2z"} to <i>{q}</i> = {g} it is {dec((near ? one : two).far, 3)}.
          </p>
          {five ? (
            <>
              <p>
                If α and β lie in an ideal, so does {near ? "β" : "2β"} − γα, and it is smaller than α.{" "}
                {(near ? one : two).far > 1e-9 ? (
                  <>
                    Here it is not 0. <b>So α is not the smallest</b> element of the ideal.
                  </>
                ) : (
                  <>
                    Here it is 0: <b>{near ? "β" : "2β"} = γα</b>.
                  </>
                )}
              </p>
              {(near ? one : two).far > 1e-9 && <p>If α is the smallest, {near ? "z" : "2z"} can only be a number of the ring itself. Try to pull it there.</p>}
            </>
          ) : near ? (
            <p>{one.far < 1e-9 ? "It is the centre of the disc. So a divides b." : "So b − qa is smaller than a, and not 0. This is ordinary division."}</p>
          ) : two.far < 1e-9 ? (
            <p>So 2b − δa is 0, and of no use. But δ is not 0 modulo 2. So it has an inverse ε modulo 2, and another combination of a and b, with the factor ε at b, is ½a.</p>
          ) : (
            <p>So 2b − δa is smaller than a, and not 0. Division fails for a and b, and this combination does not.</p>
          )}
        </Say>
      </div>
    </>
  );
}
