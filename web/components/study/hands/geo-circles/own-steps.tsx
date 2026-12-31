"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import "../geo-triangle/triangle.css";
import { way, type P, type Pair } from "./round";

const v = seen(150);
const say = ([p, q]: Pair) => (q === 0 ? "∞" : (p < 0 ? "−" : "") + Math.abs(p) + (q === 1 ? "" : `/${q}`));
/** The real numbers with ∞ on a circle. */
const place = ([p, q]: Pair): P => { const d = p * p + q * q; return [(2 * p * q) / d, (p * p - q * q) / d]; };
/** A map with whole numbers, used again and again. */
export default function OwnSteps() {
  const [m, put] = useState([2, 1, -1, 1]);
  const [first, begin] = useState(0);
  const [a, b, c, d] = m;
  const det = a * d - b * c;
  const tr = a + d;
  const id = b === 0 && c === 0 && a === d;
  const list = det ? way(m, [first, 1], 12) : [];
  const tau = (tr * tr) / det;
  const period = id ? 1 : ({ 0: 2, 1: 3, 2: 4, 3: 6 } as Record<number, number>)[tau];
  const shown = list.slice(0, 8);
  const entry = (i: number, name: string) => <Scrub key={i} value={m[i]} min={-5} max={5} label={name} on={(x) => put(m.map((y, j) => (j === i ? x : y)))} />;
  return (
    <>
      <div className="dial"><span>The map ({entry(0, "a")} z + {entry(1, "b")}) / ({entry(2, "c")} z + {entry(3, "d")})</span></div>
      <Dial id="steps-first" label={<>Begin with {first}</>} value={first} min={-5} max={5} on={begin} says={String(first)} />
      <div className="duo duo--even">
        <Sheet says="The real numbers and infinity on a circle, and the way of the first number">
          <circle className="hair" cx={v.x([0, 0])} cy={v.y([0, 0])} r={150} />
          {([[0, 1], [1, 1], [1, 0], [-1, 1]] as Pair[]).map((x) => { const p = place(x); return <text key={say(x)} className="mark" textAnchor="middle" x={v.x([p[0] * 1.13, 0])} y={v.y([0, p[1] * 1.13]) + 6}>{say(x)}</text>; })}
          {list.length > 0 && <path className="with" d={v.d(list.map(place), false)} />}
          {list.map((x, j) => <circle key={j} className={j ? "crumb" : "tick"} cx={v.x(place(x))} cy={v.y(place(x))} r={j ? 4 : 6.5} />)}
        </Sheet>
        <div className="duo__say" aria-live="polite">
          {det === 0 ? <p>The determinant is 0, so this is no fractional linear map. With four zeros no point has an image. In all other cases one point has none, and all the others go to the same place.</p> : (
            <>
              <p>{shown.map(say).join(" → ")} → …</p>
              <p>Trace {tr}, determinant {det}. The square of the trace over the determinant is {(100 * tr * tr) % det === 0 ? "" : "about "}{dec(tau, 2)}.</p>
              <p>{period ? (period === 1 ? "This is the identity." : `It is home after ${period} steps.`) : tau === 4 ? "It is a shift in another coordinate, with one fixed point. It never comes home." : tau > 0 && tau < 4 ? "It turns, but not by a rational part of a full turn. It never comes home." : "Two points stay fixed. All others come closer and closer to one of these two. It never comes home."}</p>
              {!!tau && tau < 0 && <p>Here κ is negative. The two fixed points cut the circle into two arcs, and each point that is not fixed jumps from one arc to the other at each step.</p>}
            </>
          )}
        </div>
      </div>
    </>
  );
}
