"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { cut, rooms, type Net } from "./cut";
import { press } from "./tyre";
import "./labels.css";

const [LEFT, RIGHT, TOP]: [number, number][] = [[40, 440], [480, 440], [260, 58.95]];
const NET = cut(cut({ corners: [LEFT, RIGHT, TOP].map((at, i) => ({ at, of: [i] })), triangles: [[0, 1, 2]] } as Net));
/** The three coordinates of a corner of the net, from its place. */
const coordinates = ([x, y]: [number, number]) => {
  const c2 = (LEFT[1] - y) / (LEFT[1] - TOP[1]);
  const c1 = (x - LEFT[0] - c2 * (TOP[0] - LEFT[0])) / (RIGHT[0] - LEFT[0]);
  return [1 - c1 - c2, c1, c2];
};
/** The label from a map of the triangle to itself: the first coordinate that is positive and does not grow. */
const from = (f: (x: number[]) => number[]) =>
  NET.corners.map(({ at, of }) => {
    const x = coordinates(at);
    const y = f(x);
    return of.find((i) => y[i] <= x[i] + 1e-3)!;
  });
const GIVEN: { name: string; labels: number[]; map?: string }[] = [
  { name: "without any plan", labels: [..."0120010002100002122122000"].map(Number) },
  { name: "always the smallest", labels: NET.corners.map(({ of }) => of[0]) },
  { name: "from a turn by a third", labels: from(([a, b, c]) => [c, a, b]), map: "the turn by a third, which sends corner 0 to 1, 1 to 2 and 2 to 0" },
];

/** The reader labels a cut triangle, and the rooms with all three labels are counted with signs. */
export default function Labels() {
  const [labels, set] = useState(GIVEN[0].labels);
  const at = GIVEN.findIndex((g) => g.labels.join() === labels.join());
  const { sense, same, other } = rooms(NET, labels);
  const path = (t: readonly number[]) => `M${t.map((i) => NET.corners[i].at.join(" ")).join("L")}Z`;
  const next = (i: number) => {
    const { of } = NET.corners[i];
    set(labels.map((l, j) => (j === i ? of[(of.indexOf(l) + 1) % of.length] : l)));
  };
  return (
    <>
      <p>Touch a corner of the net, and it gets its next label. On a side only the labels of its two ends are allowed, and the three outer corners keep theirs. Or take the labels</p>
      <Choose names={GIVEN.map((g) => g.name)} at={at} on={(i) => set(GIVEN[i].labels)} label="Labels to begin with" />
      <div className="duo">
        <svg viewBox="0 0 520 490" className="art art--square labels" role="group" aria-label={`A triangle cut twice. ${same + other} small triangles have all three labels.`}>
          {NET.triangles.map((t, i) => (
            <path key={i} className="room" data-sense={sense[i] || undefined} d={path(t)} />
          ))}
          {NET.corners.map(({ at: [x, y], of }, i) =>
            of.length === 1 ? (
              <g key={i}>
                <circle className="own" cx={x} cy={y} r={16} />
                <text x={x} y={y + 6}>
                  {labels[i]}
                </text>
              </g>
            ) : (
              <g key={i} {...press(() => next(i))} aria-label={`A corner ${of.length === 2 ? `on the side of ${of[0]} and ${of[1]}` : "inside"}, label ${labels[i]}`}>
                <circle className="reach" cx={x} cy={y} r={24} />
                <circle className="spot" cx={x} cy={y} r={12.5} />
                <text x={x} y={y + 6}>
                  {labels[i]}
                </text>
              </g>
            ),
          )}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">
            {same} minus {other} is 1.
          </p>
          <p>
            In {same === 1 ? "one small triangle" : `${same} small triangles`} the labels 0, 1, 2 follow each other in the same sense as in the large one. {other ? `In ${other === 1 ? "one" : other}, with a broken rim, they follow in the other sense.` : "In none do they follow in the other sense."}
          </p>
          <p>
            {at >= 0 && GIVEN[at].map
              ? `These labels come from a map: ${GIVEN[at].map}. A label says which coordinate does not grow. The only point that stays is the centre, and it is a corner of the small triangle with all three labels.`
              : other
                ? "Try to get rid of the last one. The two numbers grow and shrink only together."
                : "Try to get rid of it. If you change a label, this triangle may be lost, but then another one has all three."}
          </p>
        </div>
      </div>
    </>
  );
}
