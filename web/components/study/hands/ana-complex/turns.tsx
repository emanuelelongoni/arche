"use client";

import { Scrub } from "../kit";
import { dec } from "../numbers";
import { crossings, polar, regions, turns, type Point } from "./loops";
import { at, CX, CY, Hold, Plane, Said } from "./plane";
import { Begin, Corners, Line, ways } from "./way";

const own = ways(3);
const signed = (n: number) => (n > 0 ? "+" : "−") + Math.abs(n);

/** The ray stands a little beside the angle that is chosen, in degrees: so it hardly ever runs through a corner. */
const BESIDE = 0.137;

/** The reader's own wire: first a ray with its crossings, then the number of each region and a point that moves. */
export default function Turns({ show = "ray" }: { show?: "ray" | "regions" }) {
  const { w, ray, a } = own.use();
  const set = (v: typeof w) => own.set({ w: v });
  const o: Point = [0, 0];
  const n = turns(w, show === "ray" ? o : a);
  const all = crossings(w, o, ray + BESIDE);
  const end = polar(6, (ray + BESIDE) / 360);
  return (
    <>
      <p>{show === "ray" ? "Bend your own wire: pull its corners. The dark point is 0, and the ray can be turned. Or begin with a wire" : "This is your wire again, with numbers in the regions where there is room. Pull the ring to find the number at its centre. It moves in steps of 0.1, so it may skip narrow regions."}</p>
      {show === "ray" && <Begin w={w} set={set} />}
      <div className="duo">
        <Plane label="A closed wire with six corners">
          {(svg) => (
            <>
              {show === "ray" && <path className="pl-ray" d={`M${CX} ${CY}L${at(end)}`} />}
              <Line w={w} />
              {show === "regions" &&
                regions(w).map((r) => (
                  <text key={r.at.join()} className="pl-num" x={CX + 54 * r.at[0]} y={CY - 54 * r.at[1] + 8}>
                    {dec(r.n, 0)}
                  </text>
                ))}
              <Corners svg={svg} w={w} set={set} />
              {show === "ray" ? (
                <>
                  <circle className="pl-post" cx={CX} cy={CY} r={6} />
                  {all.map((c, i) => (
                    <g key={i} transform={`translate(${at(c.at)})`}>
                      <circle className={c.sign > 0 ? "pl-post" : "pl-ring"} r={6} />
                      <text className="pl-num" x={18} y={-8}>
                        {signed(c.sign)}
                      </text>
                    </g>
                  ))}
                </>
              ) : (
                <Hold svg={svg} p={a} set={(p) => own.set({ a: p })} step={0.1} kind="b" label="The point a" />
              )}
            </>
          )}
        </Plane>
        <Said tall="11em">
          {show === "ray" ? (
            <>
              <p>
                Chosen angle of the ray: <Scrub value={ray} min={0} max={355} step={5} px={8} label="Chosen angle of the ray" show={(v) => `${v}°`} on={(v) => own.set({ ray: v })} />.
              </p>
              {n === null ? (
                <p className="big">The wire runs through 0. There is no number of turns.</p>
              ) : (
                <>
                  <p className="big">
                    {all.length ? all.map((c) => signed(c.sign)).join(" ") + ` ${all.length > 1 ? "gives" : "alone:"} ${dec(n, 0)}` : "No crossing: 0"}
                  </p>
                  <p>Turn the ray. The crossings may come and go, but the sum stays {dec(n, 0)}. Then pull the wire over 0.</p>
                </>
              )}
            </>
          ) : n === null ? (
            <p className="big">The point lies on the wire. It has no number.</p>
          ) : (
            <>
              <p className="big">Round your point the wire goes {n === 0 ? "0 times" : `${Math.abs(n) === 1 ? "once" : `${Math.abs(n)} times`}${n < 0 ? ", clockwise" : ""}`}.</p>
              <p>Inside a region nothing changes. When the point steps over a single piece of the wire from its right side to its left side, the number grows by 1. Right and left are meant in the direction of the arrows.</p>
            </>
          )}
        </Said>
      </div>
      {show === "ray" && <p className="lab">The ray is drawn {dec(BESIDE, 3)}° beyond the chosen angle, and the crossings are counted there. That keeps it away from most corners.</p>}
    </>
  );
}
