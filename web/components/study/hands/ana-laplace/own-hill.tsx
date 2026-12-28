"use client";

import { useRef, useState } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { One, Pull, Say, back, graph, round, scale, through } from "../ana-ends/draw";
import { CYCLOID, HEIGHTS, falls, place, time } from "./hill";

const GIVEN = [
  { name: "a straight slope", across: HEIGHTS.map((y) => round(1.6 * y, 0.01)) },
  { name: "the cycloid, in eight pieces", across: CYCLOID },
  { name: "a flat foot", across: [0, 0.9, 1.1, 1.2, 1.3, 1.4, 1.5, 1.55, 1.6] },
  { name: "free fall", across: HEIGHTS.map(() => 0) },
];
const X = scale(0, 2.2, 30, 570);
const Y = scale(0, 1.1, 290, 20);
const H = scale(0, 1, 30, 570);

/** The reader's own track, one metre high, and the time of the way down from every height. */
export default function OwnHill() {
  const [across, put] = useState(GIVEN[0].across);
  const [h, from] = useState(0.25);
  const svg = useRef<SVGSVGElement>(null);
  const [all, part] = [time(across, 1), time(across, h)];
  const times = Array.from({ length: 41 }, (_, i) => time(across, (i / 40) ** 2));
  const top = Math.max(...times, 0.8);
  const Z = scale(0, top, 440, 342);
  const less = (1 - part / all) * 100;
  return (
    <>
      <p>Bend the track. A bead starts at its top, one metre high, and another one lower down, where you put it. There is no friction.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.across.join() === across.join())} on={(i) => put(GIVEN[i].across)} label="A track to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 450" className="art" role="group" aria-label={`From the top ${dec(all)} seconds, from ${dec(h)} metres ${dec(part)} seconds`}>
          <path className="axis" d="M30 290H570M30 440H570" />
          <path className="pl-a" d={through(across.map((x, i) => [X(x), Y(HEIGHTS[i])]))} />
          {across.map((x, i) => i > 0 && <One key={i} svg={svg} along="x" x={X(x)} y={Y(HEIGHTS[i])} v={x} lo={0} hi={2.2} step={0.01} to={back(0, 2.2, 30, 570)} kind="a" label={`How far the track is from its foot at the height ${dec(HEIGHTS[i])}`} on={(to) => put(across.map((o, j) => (j === i ? to : o)))} />)}
          <circle cx={X(place(across, h)).toFixed(1)} cy={Y(h).toFixed(1)} r={9} className="dot-b" />
          <text x={570} y={316} data-end="">
            the time down, from each height
          </text>
          <path className="pl-dots" d={graph((s) => falls(s ** 2), 0, 1, (s) => H(s ** 2), Z)} />
          <path className="pl-a" d={graph((s) => time(across, s ** 2), 0, 1, (s) => H(s ** 2), Z, 200)} />
          <circle cx={H(h).toFixed(1)} cy={Z(part).toFixed(1)} r={9} className="dot-b" />
        </svg>
        <Say tall="14em">
          <p className="big">
            {dec(all)} seconds from the top{h < 1 && `, ${dec(part)} from below`}.
          </p>
          <p>
            {h === 1
              ? "Both beads start at the top. Let the second one start lower."
              : less > 4
                ? `The lower bead starts at ${dec(h)} metres and needs ${dec(less, 0)} per cent less time.`
                : less < -4
                  ? `The lower bead starts at ${dec(h)} metres and needs ${dec(-less, 0)} per cent more time than the one from the top.`
                  : `The lower bead starts at ${dec(h)} metres, and the two arrive at nearly the same moment.`}
          </p>
          <p>The dotted line is the free fall. From {dec(h)} metres it takes {dec(falls(h))} seconds{part - falls(h) < 0.005 ? ", as on your track." : "."}</p>
        </Say>
      </div>
      <Pull name="The height at which the second bead starts" says={`from ${dec(h)} m`} value={h} min={0.05} max={1} step={0.01} on={from} />
    </>
  );
}
