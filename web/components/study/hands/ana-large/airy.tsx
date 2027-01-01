"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, graph, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { airy, light, shadow } from "./near";

const X = (x: number) => 20 + 35 * (x + 8);
const Y = (y: number) => 120 - 160 * y;
const T = (t: number) => 230 + 52 * t;

/** Airy's function with its two approximations, and the phase that belongs to each place. */
export default function Airy() {
  const [at, setAt] = useState(-30);
  const x = at / 10;
  const c = x <= 0 ? Math.sqrt(-x) : 0;
  const f = (t: number) => t ** 3 / 3 + x * t;
  const V = (v: number) => 355 - 8 * v;
  const near = x < 0 ? light(x) : x > 0 ? shadow(x) : null;
  const value = airy(x);
  return (
    <>
      <p>
        The place is <i>x</i> = <Scrub value={at} min={-80} max={40} px={6} label="The place, in tenths" show={(v) => dec(v / 10, 1)} on={setAt} />. On the left there is light, on the right shadow.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label={`Above, Airy's function with the value ${dec(value, 3)} at the place. Below, the phase, with ${x < 0 ? "two stationary points" : x > 0 ? "no stationary point" : "one stationary point"}.`}>
          <path className="axis" d={`M10 ${Y(0)}H450M${X(0)} 15V225`} />
          <path className="rl-dash" d={graph(light, X, (y) => Math.max(5, Y(y)), -8, -0.12, 300)} />
          <path className="rl-dash" d={graph(shadow, X, (y) => Math.max(5, Y(y)), 0.03, 4, 120)} />
          <path className="rl-a" d={graph(airy, X, Y, -8, 4, 300)} />
          <path className="axis" d={`M${X(x)} 15V225`} />
          <circle className="rl-dot" cx={X(x)} cy={round(Y(value))} r="6" />
          <path className="axis" d="M20 250H440" />
          <path className="rl-b" d={graph(f, T, (v) => Math.min(452, Math.max(258, V(v))), -4, 4, 200)} />
          {x < 0 && [c, -c].map((t) => <path key={t} className="axis" d={`M${T(t) - 34} ${round(V(f(t)))}h68`} />)}
          {x <= 0 && (x < 0 ? [c, -c] : [0]).map((t) => <circle key={t} className="rl-dot--b" cx={round(T(t))} cy={round(V(f(t)))} r="6" />)}
        </svg>
        <Said tall="15em">
          <p className="big">
            Ai({dec(x, 1)}) = {dec(value, 4)}
          </p>
          <p>{near === null ? "Exactly at the border neither formula applies." : `The formula for ${x < 0 ? "the light" : "the shadow"} gives ${dec(near, 4)}. It is the dashed curve.`}</p>
          <p>
            Below stands the phase <i>t</i>³/3 + <i>xt</i>. {x < 0 ? "It stands still at two places, and each gives a wave." : x > 0 ? "It stands still nowhere." : "The two places have met."}
          </p>
          <p>{x < 0 ? "Look for a dark place. Then go to the border and see the two places meet." : "How fast does the light fade in the shadow?"}</p>
        </Said>
      </div>
    </>
  );
}
