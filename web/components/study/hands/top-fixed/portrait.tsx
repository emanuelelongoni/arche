"use client";

import { useRef, useState } from "react";
import { Grip, Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { clamp, dec } from "../numbers";
import { face, flow } from "./near";

const M = 2;
const X = (x: number) => 230 + 105 * x;
const Y = (y: number) => 230 - 105 * y;
const U = (t: number) => 150 + 4 * t;
const V = (d: number) => 130 - 3.2 * d;
const STARTS = Array.from({ length: 12 }, (_, i) => [1.15 * Math.cos((Math.PI * i) / 6 + 0.2), 1.15 * Math.sin((Math.PI * i) / 6 + 0.2)]);
const SAYS: Record<ReturnType<typeof face>, [string, string]> = {
  saddle: ["A saddle", "The resting point itself stays. Other motions that start exactly on one line come in. All the rest go away in the end, even those that first come nearer. The resting point is not stable."],
  "node in": ["A node, coming in", "Every motion tends to the resting point. Each one but the rest itself has a direction in the end, that of an eigenvector. It can depend on the start."],
  "node out": ["A node, going out", "Every motion except the rest itself goes away."],
  "focus in": ["A focus, coming in", "Every motion except the rest itself turns round the point for ever and tends to it."],
  "focus out": ["A focus, going out", "Every motion except the rest itself turns round the point and goes away."],
  centre: ["A centre", "Every motion except the rest itself runs on an ellipse. The smallest change of the trace destroys this picture."],
  border: ["On the border", "One eigenvalue is 0. There is more than one resting point here."],
};

/** Trace and determinant as a point on a map, and the motions that belong to it. */
export default function Portrait() {
  const [t, setT] = useState(-5);
  const [d, setD] = useState(10);
  const map = useRef<SVGSVGElement>(null);
  const [T, D] = [t / 10, d / 10];
  const f = face(T, D);
  const ways = STARTS.flatMap((p) => [flow(p, T, D, 0.03, 500, M * 1.05), flow(p, T, D, -0.03, 260, M * 1.05).reverse()]);
  const heads = STARTS.map((p) => flow(p, T, D, 0.03, 3, 9)).map(([a, , , b]) => {
    const [x, y] = [X(b[0]) - X(a[0]), Y(b[1]) - Y(a[1])];
    const l = Math.hypot(x, y) || 1;
    const [i, j] = [x / l, y / l];
    const [u, v] = [X(a[0]), Y(a[1])];
    return `M${round(u + 6 * i)} ${round(v + 6 * j)}L${round(u - 5 * i - 5 * j)} ${round(v - 5 * j + 5 * i)}L${round(u - 5 * i + 5 * j)} ${round(v - 5 * j - 5 * i)}Z`;
  });
  const put = (a: number, b: number) => {
    setT(clamp(Math.round(a), -30, 30));
    setD(clamp(Math.round(b), -20, 30));
  };
  return (
    <>
      <p>
        The trace is <Scrub value={t} min={-30} max={30} px={6} label="The trace, in tenths" show={(v) => dec(v / 10, 1)} on={setT} /> and the determinant <Scrub value={d} min={-20} max={30} px={6} label="The determinant, in tenths" show={(v) => dec(v / 10, 1)} on={setD} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label={`Motions near the resting point: ${SAYS[f][0]}`}>
          <path className="axis" d={`M20 230H440M230 20V440`} />
          {ways.map((w, i) => w.length > 1 && <path key={i} className="rl-pale" style={{ strokeWidth: 1.6 }} d={"M" + w.filter((_, j) => j % 3 === 0 || j === w.length - 1).map(([x, y]) => `${round(X(x))} ${round(Y(y))}`).join("L")} />)}
          <path className="rl-dot--b" d={heads.join("")} />
          <circle className="rl-dot--ink" cx={230} cy={230} r={5} />
        </svg>
        <Said tall="24em">
          <p className="big">{SAYS[f][0]}</p>
          <p>{SAYS[f][1]}</p>
          <svg viewBox="0 0 300 210" className="art" ref={map} role="group" aria-label="The map of all cases: the trace to the right, the determinant upwards">
            <path className="axis" d={`M${U(-32)} ${V(0)}H${U(32)}M${U(0)} ${V(-22)}V${V(32)}`} />
            <path className="rl-dash" d={"M" + Array.from({ length: 45 }, (_, i) => i - 22).map((v) => [v * 1.5, (v * 1.5) ** 2 / 40]).filter(([, b]) => b <= 31).map(([a, b]) => `${round(U(a))} ${round(V(b))}`).join("L")} />
            <text className="rl-right" x={U(31)} y={V(0) + 18}>trace</text>
            <text className="rl-left" x={U(0) + 10} y={V(-20) + 4}>saddles</text>
            <Grip svg={map} x={U(t)} y={V(d)} now={d} min={-20} max={30} says={`trace ${dec(T, 1)}, determinant ${dec(D, 1)}`} kind="b" label="The matrix on the map" move={(x, y) => put((x - 150) / 4, (130 - y) / 3.2)} nudge={(e, up) => (up ? put(t, d + e) : put(t + e, d))} />
          </svg>
        </Said>
      </div>
    </>
  );
}
