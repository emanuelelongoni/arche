"use client";

import { useRef, useState, type CSSProperties } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { across, heightIsMedian, names, twice, type Point } from "./figures";
import "./carry.css";

const BOX: Point = [460, 380];
const EVEN: Point[] = [[90, 310], [370, 310], [230, 310 - 140 * Math.sqrt(3)]];
const GIVEN: { name: string; t: Point[] }[] = [
  { name: "no equal sides", t: [[60, 280], [410, 320], [190, 90]] },
  { name: "two equal sides", t: [[130, 330], [330, 330], [230, 70]] },
  { name: "a right angle", t: [[90, 320], [390, 320], [90, 110]] },
  { name: "three equal sides", t: EVEN },
];
const NAMES = ["A", "B", "C"];
const middle = (t: Point[], i: number): Point => [0, 1].map((k) => (t[(i + 1) % 3][k] + t[(i + 2) % 3][k]) / 2) as Point;
const median = (t: Point[], i: number): Point => [0, 1].map((k) => middle(t, i)[k] - t[i][k]) as Point;
const height = (t: Point[], i: number): Point => [t[(i + 2) % 3][1] - t[(i + 1) % 3][1], t[(i + 1) % 3][0] - t[(i + 2) % 3][0]];
const path = (p: Point, v: Point) => `M${across(p, v, BOX).map((q) => q.join(" ")).join("L")}`;
const R1 = (v: number) => Math.round(v * 10) / 10;

/** A coordinate in words. That of the upper corner of a triangle with three equal sides is not whole. */
const told = (v: number) => (Number.isInteger(v) ? v : `about ${dec(v)}`);

const Corners = ({ t, heights }: { t: Point[]; heights: boolean }) => {
  const lines = t.flatMap((p, i) => [across(p, median(t, i), BOX), ...(heights ? [across(p, height(t, i), BOX)] : [])]);
  return names(t, BOX, 0, lines).map(([x, y], i) => (
    <text key={i} className="cap" x={R1(x)} y={R1(y)}>
      {NAMES[i]}
    </text>
  ));
};

/** A triangle with three equal sides, the reader's triangle, and what an affine map makes of medians and heights. */
export default function OneTriangle() {
  const [t, set] = useState(GIVEN[0].t);
  const [heights, look] = useState(1);
  const svg = useRef<SVGSVGElement>(null);
  const put = (i: number, x: number, y: number) => {
    const next = t.map((p, k): Point => (k === i ? [clamp(Math.round(x / 10) * 10, 30, 430), clamp(Math.round(y / 10) * 10, 40, 340)] : p));
    if (Math.abs(twice(next)) >= 12000) set(next);
  };
  const good = [0, 1, 2].filter((i) => heightIsMedian(t, i));
  const what = heights ? "heights" : "medians";
  return (
    <>
      <p>An affine map carries the left triangle to yours, corner by corner. Drag your corners, and see where the lines arrive.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.t.every((p, i) => p[0] === t[i][0] && p[1] === t[i][1]))} on={(i) => set(GIVEN[i].t)} label="A triangle to begin with" />{" "}
      <Choose names={["the medians", "the heights"]} at={heights} on={look} label="Which lines" />
      <div className="duo duo--even">
        <svg viewBox="0 0 460 380" className="art art--square" role="img" aria-label={`A triangle with three equal sides and its ${what}`}>
          <path className="sheet-shape" d={`M${EVEN.map((p) => p.map(R1).join(" ")).join("L")}Z`} />
          {EVEN.map((p, i) => (
            <path key={i} className="hop hop-a" d={path(p, median(EVEN, i))} />
          ))}
          <Corners t={EVEN} heights={false} />
        </svg>
        <svg ref={svg} viewBox="0 0 460 380" className="art art--square" role="group" aria-label={`Your triangle, the images of the ${what}, and its own ${what}`}>
          <path className="sheet-shape" d={`M${t.map((p) => p.map(R1).join(" ")).join("L")}Z`} />
          {t.map((p, i) => (
            <path key={i} className="hop hop-a" d={path(p, median(t, i))} />
          ))}
          {heights === 1 && t.map((p, i) => <path key={i} className="hop hop-b" strokeDasharray="8 7" d={path(p, height(t, i))} />)}
          <Corners t={t} heights={heights === 1} />
          {t.map((p, i) => (
            <Grip key={i} svg={svg} x={R1(p[0])} y={R1(p[1])} now={Math.round(p[0])} min={30} max={430} says={`${told(p[0])}, ${told(p[1])}`} kind="a" label={`Corner ${NAMES[i]}`} move={(x, y) => put(i, x, y)} nudge={(d, up) => (up ? put(i, p[0], p[1] - d * 10) : put(i, p[0] + d * 10, p[1]))} />
          ))}
        </svg>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as CSSProperties}>
        {!heights ? (
          <>
            <p className="big">The medians arrive as the medians of your triangle.</p>
            <p>The map sends the middle of a side to the middle of a side. So the common point on the left arrives as a common point of your medians, whatever your triangle is.</p>
          </>
        ) : (
          <>
            <p className="big">
              {good.length === 3 ? "All three heights arrive as heights." : good.length === 1 ? `Only the height from ${NAMES[good[0]]} arrives as a height.` : "None of the heights arrives as a height."}
            </p>
            <p>
              {good.length === 3
                ? "Your triangle has the shape of the left one."
                : good.length === 1
                  ? `The two sides at ${NAMES[good[0]]} are equally long. The other two images are full lines, and your own heights there are broken lines.`
                  : "The full lines are the images. They run to the middles of the sides, since on the left a height is also a median. Your own heights are the broken lines."}{" "}
              {good.length < 3 && "The full lines meet because they met on the left. For the broken lines this proves nothing."}
            </p>
          </>
        )}
      </div>
    </>
  );
}
