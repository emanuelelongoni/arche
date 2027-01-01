"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { cubes, sum3, type C } from "./radical";
import "../fld-between/between.css";

/** Pixels for one unit on the left: the open point can be as far out as 4 in each direction. */
const UNIT = 20;
const ORDERS = [[0, 1, 2], [1, 2, 0], [2, 0, 1], [0, 2, 1], [2, 1, 0], [1, 0, 2]];
const say = (z: C, d = 1) => `${z[0].toFixed(d).replace("-", "−")}${Math.abs(z[1]) < 0.5 * 10 ** -d ? "" : `${z[1] < 0 ? " − " : " + "}${Math.abs(z[1]).toFixed(d)}i`}`;

/** Three roots with the sum 0 that can be dragged, the six values of Lagrange's sum, and its cube. */
export default function Six() {
  const svg = useRef<SVGSVGElement>(null);
  const [two, put] = useState<C[]>([[1.8, 0.4], [-0.4, 1.3]]);
  const [at, go] = useState(0);
  const x: C[] = [...two, [-two[0][0] - two[1][0], -two[0][1] - two[1][1]]];
  const values = ORDERS.map((o) => sum3(o.map((i) => x[i])));
  const px = (z: C, k = UNIT) => [110 + k * z[0], 110 - k * z[1]].map((t) => Math.round(t * 100) / 100);
  const far = Math.max(1.5, ...values.map((v) => Math.hypot(...v)));
  const set = (i: number, z: C) => put(two.map((w, j) => (j === i ? ([Math.max(-2, Math.min(2, z[0])), Math.max(-2, Math.min(2, z[1]))] as C) : w)));
  const { pair, same } = cubes(x);
  const mine = at < 3 ? 0 : 1;
  const next = (step: "round" | "swap") => {
    const o = ORDERS[at];
    const to = step === "round" ? [o[1], o[2], o[0]] : [o[0], o[2], o[1]];
    go(ORDERS.findIndex((q) => q.join() === to.join()));
  };
  return (
    <>
      <p>Drag one of the two filled points. The open point moves so that the sum stays 0. Then change the order. On the right is one value of u for each of the six orders, on a scale of their own. Some can coincide.</p>
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 220 220" className="art" style={{ maxWidth: 300 }} role="group" aria-label="The three roots">
          <path d="M4 110H216M110 4V216" className="btw__axis" />
          {x.map((z, i) => {
            const [u, v] = px(z);
            return (
              <g key={i}>
                {i < 2 ? (
                  <Grip svg={svg} x={u} y={v} now={Math.round(z[0] * 10) / 10} min={-2} max={2} says={say(z)} kind="a" label={`Root ${ORDERS[at].indexOf(i) + 1}`} move={(a, b) => set(i, [(a - 110) / UNIT, (110 - b) / UNIT])} nudge={(d, up) => set(i, up ? [z[0], z[1] + d / 10] : [z[0] + d / 10, z[1]])} />
                ) : (
                  <circle cx={u} cy={v} r={7} className="btw__open" />
                )}
                <text x={u + 14} y={v - 10} className="btw__name">x<tspan dy="4" fontSize="11">{ORDERS[at].indexOf(i) + 1}</tspan></text>
              </g>
            );
          })}
        </svg>
        <svg viewBox="0 0 220 220" className="art" style={{ maxWidth: 300 }} role="img" aria-label="One value of u for each of the six orders">
          <path d="M4 110H216M110 4V216" className="btw__axis" />
          {[[0, 1, 2], [3, 4, 5]].map((t, i) => (
            <path key={i} d={`M${t.map((k) => px(values[k], 92 / far).join(" ")).join("L")}Z`} className={(i === 0) === at < 3 ? "btw__dash" : "btw__line"} />
          ))}
          {values.map((v, k) => {
            const [a, b] = px(v, 92 / far);
            return <circle key={k} cx={a} cy={b} r={k === at ? 9 : 5.5} className={k === at ? "btw__root" : "btw__open"} />;
          })}
        </svg>
      </div>
      <p className="hands__acts">
        <button type="button" onClick={() => next("round")}>All move round</button> <button type="button" onClick={() => next("swap")}>Exchange the last two</button>
      </p>
      <div aria-live="polite">
        <p className="big"><i>u</i> ≈ {say(values[at], 2)}, and <i>u</i>³ ≈ {say(pair[mine])}</p>
        <p>The large point is the value of <i>u</i> for this order. {same ? "Two roots coincide, so all six orders give the same third power." : <>The three orders that arise from it by moving round all give the same third power. For the other three orders it is about {say(pair[1 - mine])}.</>}</p>
      </div>
    </>
  );
}
