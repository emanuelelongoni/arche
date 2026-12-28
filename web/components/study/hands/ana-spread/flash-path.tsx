"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { One, Say, back, round, scale, through } from "../ana-ends/draw";
import { type Point, heard, loud } from "./flash";

const GIVEN: { name: string; path: Point[]; who: number }[] = [
  { name: "a long flash", path: [[0.8, 1.9], [2.4, 2.4], [4, 2.1], [5.4, 1.3]], who: 0.6 },
  { name: "straight down", path: [[3, 2.7], [3, 1.8], [3, 0.9], [3, 0]], who: 1 },
  { name: "an arc around you", path: [-45, -15, 15, 45].map((w): Point => [round(3 + 2.5 * Math.sin((w * Math.PI) / 180), 0.05), round(2.5 * Math.cos((w * Math.PI) / 180), 0.05)]), who: 3 },
];
const X = scale(0, 6, 30, 570);
const Y = scale(0, 3, 300, 30);
const [STEP, COUNT] = [0.5, 44];
const T = scale(0, STEP * COUNT, 30, 570);

/** A flash that is over in a moment, and its thunder. */
export default function FlashPath() {
  const [{ path, who }, put] = useState({ path: GIVEN[0].path, who: GIVEN[0].who });
  const svg = useRef<SVGSVGElement>(null);
  const me: Point = [who, 0];
  const [from, to] = heard(path, me);
  const bars = loud(path, me, STEP, COUNT);
  const top = Math.max(...bars);
  const move = (i: number, x: number, y: number) => put({ who, path: path.map((p, j) => (j === i ? [clamp(round(x, 0.05), 0, 6), clamp(round(y, 0.05), 0, 3)] : p)) });
  const same = (a: Point[], b: Point[]) => a.flat().join() === b.flat().join();
  return (
    <>
      <p>Bend the flash, and walk about below it. The picture is 6 kilometres wide. The flash itself is over in a moment.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.path, path) && g.who === who)} on={(i) => put({ path: GIVEN[i].path, who: GIVEN[i].who })} label="A flash to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 460" className="art" role="group" aria-label={`Thunder from ${dec(from, 1)} to ${dec(to, 1)} seconds after the flash`}>
          <path className="axis" d="M30 300H570" />
          <path className="pl-b" d={through(path.map(([x, y]) => [X(x), Y(y)]))} />
          {path.map(([x, y], i) => (
            <Grip
              key={i}
              svg={svg}
              x={Number(X(x).toFixed(1))}
              y={Number(Y(y).toFixed(1))}
              now={x}
              min={0}
              max={6}
              says={`${dec(x)} kilometres along, ${dec(y)} high`}
              kind="b"
              label={`Point ${i + 1} of the flash`}
              move={(px, py) => move(i, back(0, 6, 30, 570)(px), back(0, 3, 300, 30)(py))}
              nudge={(d, up) => move(i, x + (up ? 0 : d * 0.05), y + (up ? d * 0.05 : 0))}
            />
          ))}
          <One svg={svg} along="x" x={X(who)} y={300} v={who} lo={0} hi={6} step={0.05} to={back(0, 6, 30, 570)} kind="a" label="Where you stand, in kilometres" on={(v) => put({ path, who: v })} />
          <path className="axis" d="M30 430H570" />
          {bars.map((v, i) => v > 0 && <rect key={i} x={(T(i * STEP) + 1).toFixed(1)} y={(430 - (v / top) * 90).toFixed(1)} width={10.3} height={((v / top) * 90).toFixed(1)} className="bar" />)}
          {[0, 5, 10, 15, 20].map((s) => (
            <text key={s} x={T(s).toFixed(1)} y={454}>
              {s}
            </text>
          ))}
        </svg>
        <Say tall="13em">
          <p className="big">{to - from < 1 ? "Nearly a single clap." : `It rolls for ${dec(to - from, 1)} seconds.`}</p>
          <p>
            You hear the first of it after {dec(from, 1)} seconds, from the nearest point of the flash, and the last after {dec(to, 1)} seconds, from the farthest one.
          </p>
          <p>Below stands how loud it is, second by second. Sound needs three seconds for a kilometre. There are no echoes here.</p>
        </Say>
      </div>
    </>
  );
}
