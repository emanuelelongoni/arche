"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { QQ, dot, q, type Q } from "../lin-shared/exact";
import { Combination, Ratio, and } from "../lin-shared/parts";
import { clamp } from "../numbers";
import { area, curve, hidden, places, weights } from "./weights";
import "./dual.css";

const GIVEN = [
  { name: "0, ½, 1", t: [0, 6, 12] },
  { name: "0, ¼, 1", t: [0, 3, 12] },
  { name: "close together", t: [5, 6, 7] },
  { name: "two at one place", t: [0, 6, 6] },
  { name: "a lucky pair", t: [0, 8, 8] },
];
const [LOW, HIGH] = [-3, 5];
const X = (t: number) => 45 + t * 32.5;
const Y = (h: number) => 262 - h * 44;
const num = ([n, d]: Q) => n / d;

/** Three places and three heights of the reader's own, and the rule that finds the area from the heights. */
export default function OwnPlaces() {
  const svg = useRef<SVGSVGElement>(null);
  const [t, move] = useState(GIVEN[0].t);
  const [h, raise] = useState([1, 3, 2]);
  const at = places(t);
  // At one place there is one height: that of the first point that stands there.
  const heights = at.map((p) => h[t.indexOf(p)]);
  const w = weights(at);
  const c = curve(at, heights);
  const f = (x: number, more = 0) => c.reduceRight((s, a) => s * x + num(a), 0) + more * (x - at[0] / 12) * (x - (at[1] ?? at[0]) / 12);
  const path = (more = 0) => Array.from({ length: 61 }, (_, i) => `${X(i / 5).toFixed(1)} ${clamp(Y(f(i / 60, more)), -400, 900).toFixed(1)}`).join("L");
  const put = (i: number, x: number, y: number) => {
    const to = [clamp(Math.round(x), 0, 12), clamp(Math.round(y), LOW, HIGH)];
    if (to[0] !== t[i]) move(t.map((o, k) => (k === i ? to[0] : o)));
    // What stands at the same place is raised together.
    if (to[1] !== h[i]) raise(h.map((o, k) => (k === i || t[k] === to[0] ? to[1] : o)));
  };
  const few = at.length < 3;
  const name = (p: number) => (
    <>
      <i>p</i>(<Ratio v={q(p, 12)} />)
    </>
  );
  const total = w && dot(QQ, w, heights.map((v) => q(v)));
  const spare = QQ.mul(q(6), hidden(at));
  return (
    <>
      <p>Pull each point up and down to change the parabola, and sideways to measure at another place. Or begin with</p>
      <Choose
        names={GIVEN.map((g) => g.name)}
        at={GIVEN.findIndex((g) => g.t.join() === t.join())}
        on={(i) => {
          move(GIVEN[i].t);
          raise(h.map((v, k) => h[GIVEN[i].t.indexOf(GIVEN[i].t[k])] ?? v));
        }}
        label="Places to begin with"
      />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 480 440" className="art art--square areas" role="group" aria-label={`Heights ${heights.join(", ")} at ${at.map((p) => `${p}/12`).join(", ")}`}>
          <svg x={0} y={0} width={480} height={440} viewBox="0 0 480 440" overflow="hidden">
            <path d={`M${X(0)} ${Y(0)}L${path()}L${X(12)} ${Y(0)}Z`} className="areas__in" />
            <path d={`M${path()}`} className="hop hop-a" />
            {few && <path d={`M${path(6)}`} className="hop hop-b" />}
            <path d={`M20 ${Y(0)}H460`} className="axis" />
          </svg>
          {Array.from({ length: 13 }, (_, i) => (
            <path key={i} d={`M${X(i)} ${Y(0)}v${i % 3 ? 5 : 9}`} className="axis" />
          ))}
          {[0, 6, 12].map((i) => (
            <text key={i} x={X(i)} y={Y(0) + 28}>
              {["0", "½", "1"][i / 6]}
            </text>
          ))}
          {t.map((p, i) => (
            <Grip key={i} svg={svg} x={X(p)} y={Y(h[i])} now={h[i]} min={LOW} max={HIGH} says={`height ${h[i]} at ${p} twelfths`} kind="a" label={`Height number ${i + 1}`} move={(x, y) => put(i, (x - 45) / 32.5, (262 - y) / 44)} nudge={(d, upright) => (upright ? put(i, p, h[i] + d) : put(i, p + d, h[i]))} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          {w ? (
            <>
              <p className="lab">The area under every parabola, measured at your places</p>
              <p className="big">
                <Combination of={w.map((c, i) => ({ c, v: name(at[i]) }))} />
              </p>
              <p>
                At yours the heights are {and(heights.map((v, i) => <Ratio key={i} v={q(v)} />))}, and the area is <Ratio v={total!} />.
              </p>
              <p>
                {few
                  ? "Only two places, and still a rule. The second curve has the same two heights and the same area. But for most pairs of places there is none."
                  : w.some(([n]) => !n)
                    ? "One of the three weights is 0. The other two places are enough."
                    : w.some(([n]) => n < 0)
                      ? "One weight is negative. Raise the height there: the area gets smaller."
                      : "Pull the points up and down. The weights stay the same. They change only with the places."}
              </p>
            </>
          ) : (
            <>
              <p className="lab">{at.length === 1 ? "One place is" : "Two places are"} left</p>
              <p className="big">Here there is no rule.</p>
              <p>
                Both curves have {at.length === 1 ? "this height" : "these two heights"}, but the area under the second is {spare[0] > 0 ? "larger" : "smaller"} by <Ratio v={[Math.abs(spare[0]), spare[1]]} />. {at.length === 1 ? "One height does" : "Two heights do"} not know the area.
              </p>
              <p>The three measurements are no longer independent, and so they are no basis.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
