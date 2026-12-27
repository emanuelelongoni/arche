"use client";

import { useRef } from "react";
import { frame, type Vec } from "../contours";
import { Choose, Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { angle, best, dist, pipes, pull } from "./lands";
import "../ana-contract/maps.css";

const GIVEN: { name: string; v: Vec[] }[] = [
  { name: "a triangle", v: [[1, 1], [6, 1.6], [3, 5]] },
  { name: "a wide angle", v: [[3.6, 2.2], [0.6, 3.2], [6.6, 3]] },
  { name: "on one road", v: [[1, 2], [3, 3], [7, 5]] },
];
const own = kept({ v: GIVEN[0].v, x: [4.6, 3.6] as Vec });
const { X, Y, back } = frame({ x: [0, 7.6], y: [0, 6] }, 570, 450, 5, 5);
const NAMES = ["p", "q", "r"];

/** Three villages and a well, all of which the reader moves. The arrow says how the three strings pull at the well. */
export default function ThreeVillages() {
  const { v, x: raw } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const goal = best(v);
  const there = dist(raw, goal.at) < 0.075;
  const x = there ? goal.at : raw;
  const [now, least] = [pipes(v, x), pipes(v, goal.at)];
  const [fx, fy] = pull(v, x);
  const force = Math.hypot(fx, fy);
  const flat = Math.abs((v[1][0] - v[0][0]) * (v[2][1] - v[0][1]) - (v[1][1] - v[0][1]) * (v[2][0] - v[0][0])) < 1e-9;
  const at = v.findIndex((p) => dist(p, x) < 1e-9);
  const grid = ([a, b]: Vec): Vec => [clamp(Math.round(a * 10) / 10, 0.3, 7.3), clamp(Math.round(b * 10) / 10, 0.4, 5.7)];
  const angles = [[0, 1], [1, 2], [2, 0]].map(([i, j]) => angle(x, v[i], v[j]));
  const move = (set: (p: Vec) => void, from: Vec) => ({
    x: X(from[0]),
    y: Y(from[1]),
    now: Number(from[0].toFixed(1)),
    says: `${dec(from[0], 1)} and ${dec(from[1], 1)}`,
    move: (px: number, py: number) => set(grid(back(px, py))),
    nudge: (d: number, up: boolean) => set(grid([from[0] + (up ? 0 : d / 10), from[1] + (up ? d / 10 : 0)])),
  });
  return (
    <>
      <p>Drag the well, the full point, until the pipes are as short as possible. The broken line shows which way the three strings pull it, and how hard. The villages can be moved too. Begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.v.every((p, i) => p[0] === v[i][0] && p[1] === v[i][1]))} on={(i) => own.set({ v: GIVEN[i].v, x: [4.6, 3.6] })} label="Three villages" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 580 460" className="art art--square" role="group" aria-label="Three villages, a well, and a pipe to each village">
          {v.map((p, i) => (
            <path key={i} className="land land--high" d={`M${X(x[0])} ${Y(x[1])}L${X(p[0])} ${Y(p[1])}`} />
          ))}
          {!there && force > 1e-9 && <path className="touch" style={{ strokeWidth: 4 }} d={`M${X(x[0])} ${Y(x[1])}l${(fx * 60).toFixed(1)} ${(-fy * 60).toFixed(1)}`} />}
          {v.map((p, i) => (
            <Grip key={i} svg={svg} kind="b" label={`The village ${NAMES[i]}`} {...move((to) => own.set({ v: own.now().v.map((o, k) => (k === i ? to : o)) }), p)} />
          ))}
          {v.map((p, i) => (
            <text key={i} className="sym" x={X(p[0]) + (p[0] < x[0] ? -24 : 24)} y={Y(p[1]) + (p[1] <= x[1] ? 28 : -12)}>
              {NAMES[i]}
            </text>
          ))}
          <Grip svg={svg} kind="a" label="The well" {...move((to) => own.set({ x: to }), x)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            {there ? `This is the place. ${dec(now, 3)} of pipe, and no place needs less.` : `Your pipes have the length ${dec(now, 3)} together.`}
          </p>
          {there ? (
            goal.village >= 0 ? (
              <p>
                The best well is in the village {NAMES[goal.village]}. {flat ? "With the villages on one line it is the one in the middle." : `There the angle of the triangle is ${dec(Math.max(...[[1, 2], [0, 2], [0, 1]].filter((_, i) => i === goal.village).map(([i, j]) => angle(goal.at, v[i], v[j]) ?? 0)), 0)}°, which is 120° or more.`} The other two strings together pull no harder than one string can hold.
              </p>
            ) : (
              <p>The three pulls are in balance, and the pipes meet at {angles.map((a) => `${dec(a!, 0)}°`).join(", ")}.</p>
            )
          ) : (
            <>
              <p>{at >= 0 ? `Your well is in the village ${NAMES[at]}. The other two pull with the force ${dec(force)}, and more than 1 cannot be held.` : `The angles between them are ${angles.map((a) => (a === null ? "none" : `${dec(a, 0)}°`)).join(", ")}, and the pulls add up to a force of ${dec(force)}.`}</p>
              <p>There is a better place, and it need not be far away: go a little way as the strings pull.</p>
              <p className="lab">{now - least < 0.02 ? "You are close." : ""}</p>
            </>
          )}
          {!there && (
            <p className="hands__acts">
              <button type="button" className="drill__link" onClick={() => own.set({ x: goal.at })}>
                Show me the place
              </button>
            </p>
          )}
        </div>
      </div>
    </>
  );
}
