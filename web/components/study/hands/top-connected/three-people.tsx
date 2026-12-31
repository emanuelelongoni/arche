"use client";

import { useEffect, useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { NEAR, onCircle, onLine, pace, route, step, turn, type Spot, type World } from "./people";
import "./three-people.css";

const WORLDS: World[] = ["line", "circle", "field"];
const NAMES = ["Anna", "Ben", "Clara"];
const [CX, CY, R] = [320, 150, 112];
const sign = (d: number) => (d > 0 ? "+" : "−");
const list = (o: string) => [...o].map((c) => NAMES["ABC".indexOf(c)]).join(", ");

/** Three people who may move but never meet, on a line, on a circle and in a field. */
export default function ThreePeople() {
  const [at, go] = useState(0);
  const [line, setLine] = useState([120, 300, 500]);
  const [ring, setRing] = useState([0.25, 0.55, 0.9]);
  const [field, setField] = useState<Spot[]>([
    [160, 210],
    [330, 90],
    [480, 220],
  ]);
  const svg = useRef<SVGSVGElement>(null);
  // In the field everybody walks, a short step for each picture, so that the whole way is seen.
  const stand = useRef(field);
  const walk = useRef<{ i: number; way: Spot[] }>({ i: 0, way: [] });
  const frame = useRef(0);
  const tick = () => {
    const { i, way } = walk.current;
    const { spot, left } = pace(stand.current, i, way, 6);
    stand.current = stand.current.map((q, j) => (j === i ? spot : q));
    walk.current = { i, way: left };
    setField(stand.current);
    frame.current = left.length ? requestAnimationFrame(tick) : 0;
  };
  useEffect(() => () => cancelAnimationFrame(frame.current), []);
  const world = WORLDS[at];
  const place = (i: number): Spot => (world === "line" ? [line[i], CY] : world === "circle" ? [CX + R * Math.cos(2 * Math.PI * ring[i]), CY - R * Math.sin(2 * Math.PI * ring[i])] : field[i]);
  const move = (i: number, x: number, y: number) => {
    if (world === "line") setLine(step(line, i, x, 24, 616, NEAR));
    if (world === "circle") setRing(turn(ring, i, Math.atan2(CY - y, x - CX) / (2 * Math.PI), 0.06));
    if (world === "field") {
      const p: Spot = [clamp(x, 24, 616), clamp(y, 24, 276)];
      walk.current = { i, way: route(stand.current, i, p) };
      if (!frame.current) frame.current = requestAnimationFrame(tick);
    }
  };
  const nudge = (i: number, d: number, up: boolean) => {
    const [x, y] = place(i);
    if (world === "circle") setRing(turn(ring, i, ring[i] + 0.02 * d, 0.06));
    else move(i, x + (up ? 0 : 10 * d), y - (up ? 10 * d : 0));
  };
  const jump = () => {
    if (world === "line") setLine([line[1], line[0], line[2]]);
    if (world === "circle") setRing([ring[1], ring[0], ring[2]]);
  };
  const order = onLine(line);
  return (
    <>
      <p>Move the three people. Try to let Anna and Ben change places.</p>
      <Choose names={["on a line", "on a circular track", "in a field"]} at={at} on={go} label="Where they stand" />
      <svg ref={svg} viewBox="0 0 640 300" className="art people" role="group" aria-label={`Three people ${["on a line", "on a circle", "in a field"][at]}`}>
        {world === "line" && <path className="track" d={`M10 ${CY}H630`} />}
        {world === "circle" && <circle className="track" cx={CX} cy={CY} r={R} />}
        {world === "field" && <rect className="ground" x={4} y={4} width={632} height={292} rx={18} />}
        {[0, 1, 2].map((i) => {
          const [x, y] = place(i);
          const out = world === "circle" ? [((x - CX) / R) * 34, ((y - CY) / R) * 30 + 7] : [0, -22];
          return (
            <g key={i}>
              <Grip svg={svg} x={x} y={y} now={Math.round(world === "circle" ? ring[i] * 360 : x)} min={0} max={world === "circle" ? 360 : 640} says={world === "circle" ? `${Math.round(ring[i] * 360)} degrees` : `${Math.round(x)} across, ${Math.round(y)} down`} kind={i === 1 ? "b" : "a"} label={NAMES[i]} move={(u, v) => move(i, u, v)} nudge={(d, up) => nudge(i, d, up)} />
              <text className="cap" x={x + out[0]} y={y + out[1]}>
                {NAMES[i][0]}
              </text>
            </g>
          );
        })}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.6em" } as React.CSSProperties}>
        {world === "line" && (
          <>
            <p className="big">{list(order)}. This is one order of six.</p>
            <p>
              The signs of b − a, c − a and c − b are {sign(line[1] - line[0])}, {sign(line[2] - line[0])} and {sign(line[2] - line[1])}. While they walk, no difference becomes 0, so no sign changes.
            </p>
          </>
        )}
        {world === "circle" && (
          <>
            <p className="big">Going round from Anna: {list(onCircle(ring).slice(1))}.</p>
            <p>All three can wander round as far as they like. But whoever goes round once from Anna, against the clock, meets the others in the same order as before.</p>
          </>
        )}
        {world === "field" && (
          <>
            <p className="big">In the plane nothing stops them.</p>
            <p>There a point can be walked around, so any arrangement can become any other. On this field the three take up space. Near an edge you may have to move somebody else out of the way first.</p>
          </>
        )}
        {world !== "field" && (
          <button type="button" className="drill__link" onClick={jump}>
            Let Anna and Ben jump
          </button>
        )}
      </div>
    </>
  );
}
