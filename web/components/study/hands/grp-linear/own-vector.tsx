"use client";

import { useRef, useState, type CSSProperties } from "react";
import { Choose, Frac, Grip, signed } from "../kit";
import { clamp } from "../numbers";
import { cross, send, type Mat, type Vec } from "./small";
import "../lin-svd/own-map.css";
import "./linear.css";

const GIVEN: { name: string; g: Mat }[] = [
  { name: "a shear and more", g: [2, 1, 1, 1] },
  { name: "a quarter turn", g: [0, -1, 1, 0] },
  { name: "a diagonal one", g: [2, 0, 0, -1] },
  { name: "a slide", g: [1, 1, 0, 1] },
  { name: "twice the identity", g: [2, 0, 0, 2] },
];
const S = 39;
const [W, H] = [460, 420];
const R = 3;
const at = ([x, y]: Vec) => `${W / 2 + x * S} ${H / 2 - y * S}`;
const say = ([x, y]: Vec) => `(${signed(x)}, ${signed(y)})`;
const Mat2 = ({ m }: { m: Mat }) => (
  <span className="mat">
    {m.map((x, i) => (
      <span key={i}>{signed(x)}</span>
    ))}
  </span>
);

/** The segment from 0 to p. If p lies outside the picture, it ends at the edge with an arrowhead. */
const share = (p: Vec) => Math.min(1, 5.8 / Math.abs(p[0]), 5.3 / Math.abs(p[1]));
function Ray({ p, kind, dash }: { p: Vec; kind: string; dash?: string }) {
  const t = share(p);
  const [x, y] = [W / 2 + p[0] * t * S, H / 2 - p[1] * t * S];
  const l = Math.hypot(p[0], p[1]);
  const [a, b] = [p[0] / l, -p[1] / l];
  return (
    <>
      <path className={kind} strokeWidth={dash ? undefined : 2.6} strokeDasharray={dash} d={`M${at([0, 0])}L${x} ${y}`} />
      {t < 1 && <path className={kind} strokeWidth={dash ? undefined : 2.6} d={`M${x - 11 * a + 6 * b} ${y - 11 * b - 6 * a}L${x} ${y}L${x - 11 * a - 6 * b} ${y - 11 * b + 6 * a}`} />}
    </>
  );
}

/** A matrix, and a vector that the reader moves. In the basis v, gv the matrix always looks the same. */
export default function OwnVector() {
  const [k, pick] = useState(0);
  const [v, move] = useState<Vec>([2, -2]);
  const svg = useRef<SVGSVGElement>(null);
  const { g } = GIVEN[k];
  const w = send(g, v);
  const u = send(g, w);
  const d = cross(v, w);
  const [s, det] = [g[0] + g[3], g[0] * g[3] - g[1] * g[2]];
  const scalar = !g[1] && !g[2] && g[0] === g[3];
  const put = (x: number, y: number) => {
    const p: Vec = [clamp(Math.round(x), -R, R), clamp(Math.round(y), -R, R)];
    if (p[0] || p[1]) move(p);
  };
  /** The factor by which v is multiplied, if it stays on its line. */
  const by = v[0] ? [w[0], v[0]] : [w[1], v[1]];
  return (
    <>
      <p>Choose a matrix g, and pull the vector v. The solid line leads to v, the amber one to gv, and the dashed one to g²v. An arrowhead at the edge means that the line goes on outside the picture. Lines in the same direction cover one another. The coordinates tell where each of them ends.</p>
      <Choose names={GIVEN.map((x) => x.name)} at={k} on={pick} label="The matrix g" />
      <div className="duo duo--even">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label={`v is ${say(v)}, gv is ${say(w)}, and the image of gv is ${say(u)}`}>
          <svg x={0} y={0} width={W} height={H} viewBox={`0 0 ${W} ${H}`}>
            <path className="thin" d={`M0 ${H / 2}H${W}M${W / 2} 0V${H}`} />
            {d !== 0 && <path className="slab" d={`M${at([0, 0])}L${at(v)}L${at([v[0] + w[0], v[1] + w[1]])}L${at(w)}Z`} />}
            <Ray p={u} kind="goal" dash="5 5" />
            <Ray p={w} kind="hop hop-b" />
            {share(w) === 1 && <circle cx={W / 2 + w[0] * S} cy={H / 2 - w[1] * S} r={5} className="dot-b" />}
            <path className="hop hop-a" strokeWidth={2.6} d={`M${at([0, 0])}L${at(v)}`} />
          </svg>
          <Grip svg={svg} x={W / 2 + v[0] * S} y={H / 2 - v[1] * S} now={v[0]} min={-R} max={R} says={say(v)} kind="a" label="The vector v" move={(x, y) => put((x - W / 2) / S, (H / 2 - y) / S)} nudge={(e, up) => (up ? (v[0] || v[1] + e ? put(v[0], v[1] + e) : put(0, v[1] + 2 * e)) : v[1] || v[0] + e ? put(v[0] + e, v[1]) : put(v[0] + 2 * e, 0))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as CSSProperties}>
          <p>
            g = <Mat2 m={g} />, v = {say(v)}, gv = {say(w)}, g²v = {say(u)}.
          </p>
          {d ? (
            <>
              <p className="big">
                In the basis v, gv the matrix is <Mat2 m={[0, -det, 1, s]} />.
              </p>
              <p>
                For g²v = {signed(-det)} · v {s < 0 ? "−" : "+"} {Math.abs(s)} · gv. The trace of g is {signed(s)}, and the determinant is {signed(det)}. With another v that leaves its line you get the same matrix.
              </p>
            </>
          ) : (
            <>
              <p className="big">
                gv is <Frac n={by[0]} d={by[1]} /> times v. This is no basis.
              </p>
              <p>{scalar ? "And so it is for every v, because g is a multiple of the identity." : "You have found a line that g maps into itself. Pull v to the side."}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
