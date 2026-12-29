"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { press } from "../top-simplicial/tyre";
import { NET, OLD, between, last, moved, neighbours } from "./moved";
import "./own-walk.css";

const find = (...of: number[]) => NET.corners.findIndex((c) => c.of.join() === of.join());
const GIVEN = [
  { name: "through the centres", walk: [find(0, 1), find(0, 1, 2), find(0, 2), find(0, 2, 3), find(0, 3), find(0, 3, 4), 0, find(0, 1)] },
  { name: "along old edges", walk: [0, find(0, 1), 1, find(1, 2), 2, find(0, 2), 0] },
  { name: "a very small one", walk: [find(0, 5), find(0, 5, 6), find(5, 6), 5, find(0, 5)] },
];
const line = (w: readonly number[]) => `M${w.map((i) => NET.corners[i].at.join(" ")).join("L")}`;

/** The reader's own walk on the finer net, beside what remains of it after the push and the cut, with the threads and the triangles between. */
export default function OwnWalk() {
  const [walk, set] = useState(GIVEN[0].walk);
  const here = walk.at(-1)!;
  const home = walk.length > 1 && here === walk[0];
  const image = moved(walk);
  const fill = between(walk);
  const many = fill.filter((n) => n).length;
  const threads = [...new Set(walk)].filter((x) => last(x) !== x);
  const halves = image.length - 1;
  const triangles = many === 1 ? "one small triangle" : `${many} small triangles`;
  return (
    <>
      <p>Six old triangles, each cut into six. The numbers are the order of the old corners. Go for a walk on the small edges: touch one of the points beside you. Or begin with a round trip</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.walk.join() === walk.join())} on={(i) => set(GIVEN[i].walk)} label="A walk to begin with" />
      <div className="duo">
        <svg viewBox="42 36 376 328" className="art art--square finer" role="group" aria-label={`The finer net, with your walk of ${walk.length - 1} steps and its image.`}>
          {NET.triangles.map((t, i) => (
            <path key={i} className="small" data-between={fill[i] ? "" : undefined} d={`${line(t)}Z`} />
          ))}
          {OLD.triangles.map((t, i) => (
            <path key={i} className="old" d={`${line(t)}Z`} />
          ))}
          {halves > 0 && <path className="image" d={line(image)} />}
          <path className="mine" d={line(walk)} />
          {threads.map((x) => (
            <path key={x} className="thread" d={line([x, last(x)])} />
          ))}
          {OLD.corners.map(({ at: [x, y] }, i) => (
            <g key={i}>
              <circle className="corner" cx={x} cy={y} r={14} />
              <text x={x} y={y + 6}>
                {i}
              </text>
            </g>
          ))}
          <circle className="now" cx={NET.corners[here].at[0]} cy={NET.corners[here].at[1]} r={here < 7 ? 14 : 9} />
          {here < 7 && (
            <text className="nowtext" x={NET.corners[here].at[0]} y={NET.corners[here].at[1] + 6}>
              {here}
            </text>
          )}
          {walk.length < 40 &&
            neighbours(here).map((x) => (
              <g key={x} {...press(() => set([...walk, x]))} aria-label={`Go to ${x < 7 ? `corner ${x}` : `the centre of ${NET.corners[x].of.join(", ")}`}`}>
                <circle className="reach" cx={NET.corners[x].at[0]} cy={NET.corners[x].at[1]} r={20} />
                {x >= 7 && <circle className="spot" cx={NET.corners[x].at[0]} cy={NET.corners[x].at[1]} r={6} />}
              </g>
            ))}
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
            <p className="lab">Your walk is solid, its image broken. The dotted threads lead to the new places.</p>
            {walk.length === 1 ? (
              <>
                <p className="big">You have not set out yet.</p>
                <p>{last(here) === here ? "This corner stays where it is." : `This point is pushed to corner ${last(here)}. The thread shows it.`}</p>
              </>
            ) : (
              <>
                <p className="big">
                  Your walk has {walk.length === 2 ? "one step" : `${walk.length - 1} steps`}.
                  <br />
                  {halves ? `Its image has ${halves}.` : `Its image is only corner ${image[0]}.`}
                </p>
                <p>
                  {!many
                    ? home
                      ? "Nothing lies between them. As a sum of edges, your round trip and its image are the same."
                      : "With the threads, there is nothing to fill between them."
                    : home
                      ? `Between them ${many === 1 ? "lies" : "lie"} ${triangles}. Their borders, with the right signs, add up to the image minus your round trip. So both are in the same class.`
                      : `Between them and the threads at both ends ${many === 1 ? "lies" : "lie"} ${triangles}. Each lies in an old triangle that you have touched.`}
                </p>
                {!home && <p>Go back to where you began, and the threads at the ends cancel.</p>}
              </>
            )}
          </div>
          <p className="hands__acts">
            <button type="button" className="drill__link" disabled={walk.length === 1} onClick={() => set(walk.slice(0, -1))}>
              One step back
            </button>
            <button type="button" className="drill__link" onClick={() => set([here])}>
              A new walk from here
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
