"use client";

import { useRef, useState, type CSSProperties } from "react";
import { Choose, Grip, signed } from "../kit";
import { clamp } from "../numbers";
import { cross, send, through, type Vec } from "./small";
import "../lin-svd/own-map.css";
import "./linear.css";

const S = 34;
const R = 5;
const [W, H] = [420, 400];
type Three = [Vec, Vec, Vec];
const FROM: Three = [[1, 0], [0, 1], [1, 1]];
const GIVEN: { name: string; to: Three }[] = [
  { name: "a turn and more", to: [[3, 1], [-1, 3], [1, 3]] },
  { name: "the same three", to: [[4, 0], [0, 4], [3, 3]] },
  { name: "two exchanged", to: [[0, 4], [4, 0], [3, 3]] },
  { name: "nearly on one line", to: [[4, 1], [4, -1], [4, 0]] },
];
const at = ([x, y]: Vec) => `${(W / 2 + x * S).toFixed(1)} ${(H / 2 - y * S).toFixed(1)}`;
/** The line through 0 and v, up to the border of the picture. */
const across = (v: Vec) => {
  const k = 5.6 / Math.max(Math.abs(v[0]), Math.abs(v[1]));
  return `M${at([-k * v[0], -k * v[1]])}L${at([k * v[0], k * v[1]])}`;
};
const PENCIL: Vec[] = [[2, 1], [1, 2], [1, -1], [2, -1], [1, -2], [3, 1], [1, 3], [3, -1], [1, -3]];
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
const LABEL = ["first", "second", "third"];

/** Three lines of the plane whose images the reader chooses. All other lines follow. */
export default function OwnLines() {
  const [to, set] = useState<Three>(GIVEN[0].to);
  const svg = useRef<SVGSVGElement>(null);
  const m = through(...to);
  const g = m && m.reduce(gcd);
  const small = m && (m.map((x) => x / g!) as [number, number, number, number]);
  const same = [[0, 1], [0, 2], [1, 2]].find(([i, j]) => !cross(to[i], to[j]));
  const put = (i: number, x: number, y: number) => {
    const p: Vec = [clamp(Math.round(x), -R, R), clamp(Math.round(y), -R, R)];
    if (p[0] || p[1]) set(to.map((q, k) => (k === i ? p : q)) as Three);
  };
  const scalar = small && !small[1] && !small[2] && small[0] === small[3];
  return (
    <>
      <p>On the left are two axes, the diagonal, and nine more lines. On the right, pull three points: they say to which lines the first three go.</p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => String(x.to) === String(to))} on={(i) => set(GIVEN[i].to)} label="Three lines to begin with" />
      <div className="duo duo--even">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label="Lines before the map: the two axes, the diagonal and nine others">
          {PENCIL.map((v) => (
            <path key={String(v)} className="thin" d={across(v)} />
          ))}
          {FROM.map((v, i) => (
            <path key={i} className={`hop hop-${i === 2 ? "b" : "a"}`} strokeWidth={2.4} strokeDasharray={i === 1 ? "9 5" : undefined} d={across(v)} />
          ))}
        </svg>
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label={m ? "The images of all lines" : "Two of the three images are the same line"}>
          {small && PENCIL.map((v) => <path key={String(v)} className="thin" d={across(send(small, v))} />)}
          {to.map((v, i) => (
            <path key={i} className={`hop hop-${i === 2 ? "b" : "a"}`} strokeWidth={2.4} strokeDasharray={i === 1 ? "9 5" : undefined} d={across(v)} />
          ))}
          {to.map((v, i) => (
            <Grip
              key={i}
              svg={svg}
              x={W / 2 + v[0] * S}
              y={H / 2 - v[1] * S}
              now={v[0]}
              min={-R}
              max={R}
              says={`${v[0]}, ${v[1]}`}
              kind={i === 2 ? "b" : "a"}
              label={`The image of the ${LABEL[i]} line`}
              move={(x, y) => put(i, (x - W / 2) / S, (H / 2 - y) / S)}
              nudge={(d, up) => put(i, v[0] + (up ? 0 : d) || (up ? v[0] : v[1] ? 0 : d), v[1] + (up ? d : 0))}
            />
          ))}
        </svg>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as CSSProperties}>
        {small ? (
          <>
            <p className="big">
              Up to a factor the matrix is{" "}
              <span className="mat">
                {small.map((x, i) => (
                  <span key={i}>{signed(x)}</span>
                ))}
              </span>
              .
            </p>
            <p>{scalar ? "The three lines go to themselves. So do all others, and the matrix is a multiple of the identity." : "The way of all other lines is settled. The thin lines on the right are the images of the thin ones on the left."}</p>
          </>
        ) : (
          <>
            <p className="big">No invertible matrix does this.</p>
            <p>
              The {LABEL[same![0]]} and the {LABEL[same![1]]} line would have the same image. An invertible matrix sends different lines to different lines.
            </p>
          </>
        )}
      </div>
    </>
  );
}
