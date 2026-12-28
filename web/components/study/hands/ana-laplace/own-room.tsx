"use client";

import { useRef, useState } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { One, Pull, Say, back, scale } from "../ana-ends/draw";
import { parts, room } from "./rooms";

const GIVEN = [
  { name: "a long hall", k: [1, 0.75, 0.5, 0.25, 0.25], u: [2, 0, 1, 1.5, 0] },
  { name: "the small room", k: [1, 0, 0.5, 0, 0], u: [1, 2, 0, 0, 0] },
  { name: "the mean of two", k: [0.5, 0.5, 0, 0, 0], u: [0, 2, 0, 2, 0] },
  { name: "nothing but late", k: [0, 0, 1, 0, 0], u: [1, 2, 1, 0, 0] },
];
const [STEP, HIGH] = [58, 60];
const X = (i: number) => 68 + STEP * i;
const number = (v: number) => dec(v, 4).replace(/\.?0+$/, "");

/** The reader's own room and own recording, and one moment taken apart. */
export default function OwnRoom() {
  const [{ k, u }, put] = useState({ k: GIVEN[0].k, u: GIVEN[0].u });
  const [n, at] = useState(3);
  const svg = useRef<SVGSVGElement>(null);
  const heard = room(k, u);
  const top = Math.max(...heard, 0.5);
  const sum = parts(k, u, n);
  const rows = [
    { name: "what is sung", list: u, base: 88, mine: (j: number) => sum.some((p) => p.j === j), on: (list: number[]) => put({ k, u: list }), of: "What is sung at the time" },
    { name: "the answer to one click", list: k, base: 196, mine: (j: number) => sum.some((p) => p.age === j), on: (list: number[]) => put({ k: list, u }), of: "The answer of the room at the age" },
  ];
  return (
    <>
      <p>Pull at the bars: above, what is sung, and in the middle, how the room answers one click. Below stands what one hears.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.k.join() === k.join() && g.u.join() === u.join())} on={(i) => put({ k: GIVEN[i].k, u: GIVEN[i].u })} label="A room to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 344" className="art" role="group" aria-label={`Heard: ${heard.map(number).join(", ")}`}>
          {rows.map((r) => (
            <g key={r.name}>
              <path className="axis" d={`M30 ${r.base}H570`} />
              <text x={570} y={r.base - 40} data-end="">
                {r.name}
              </text>
              {r.list.map((v, j) => (
                <g key={j}>
                  <rect x={X(j) - 11} y={(r.base - v * (HIGH / 2)).toFixed(1)} width={22} height={(v * (HIGH / 2)).toFixed(1)} className={r.mine(j) ? "pl-fill-b" : "pl-faint"} />
                  <One svg={svg} along="y" x={X(j)} y={r.base - v * (HIGH / 2)} v={v} lo={0} hi={2} step={0.25} to={back(0, 2, r.base, r.base - HIGH)} kind="a" label={`${r.of} ${j}`} on={(to) => r.on(r.list.map((o, i) => (i === j ? to : o)))} />
                </g>
              ))}
            </g>
          ))}
          <path className="axis" d="M30 310H570" />
          {heard.map((v, i) => (
            <g key={i}>
              <rect x={X(i) - 11} y={(310 - (v / top) * 70).toFixed(1)} width={22} height={((v / top) * 70).toFixed(1)} className={i === n ? "pl-fill-b" : "bar"} />
              <text x={X(i)} y={336}>
                {i}
              </text>
            </g>
          ))}
        </svg>
        <Say tall="15em">
          <p className="big">
            At the time {n} one hears {number(heard[n])}.
          </p>
          {sum.length ? (
            <>
              <p>
                {sum.map((p) => `${number(p.u)} · ${number(p.k)}`).join(" + ")} = {number(heard[n])}
              </p>
              <p>
                {sum.length === 1
                  ? `It all comes from the time ${sum[0].j}. That sound is now ${sum[0].age ? `${sum[0].age} ${sum[0].age === 1 ? "step" : "steps"} old` : "new"}.`
                  : `The sounds of the times ${sum.map((p) => p.j).join(", ").replace(/, ([^,]*)$/, " and $1")} are now ${sum.map((p) => p.age).join(", ").replace(/, ([^,]*)$/, " and $1")} steps old. Each is answered by its age.`}
              </p>
            </>
          ) : (
            <p>No sound that was sung has now an age at which this room answers.</p>
          )}
        </Say>
      </div>
      <Pull name="The time that you listen to" says={`time ${n}`} value={n} min={0} max={heard.length - 1} step={1} on={at} />
    </>
  );
}
