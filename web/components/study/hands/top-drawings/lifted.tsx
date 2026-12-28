"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { drawn, places, zeros } from "./wave";
import "./lifted.css";

const [W, H] = [520, 360];
const [X, Y] = [500, 420];
const [TOP, LOW] = [0.4, 0.03];
const r1 = (v: number) => Math.round(v * 10) / 10;
const px = (x: number) => r1(W / 2 + X * x);
const py = (h: number) => r1(H / 2 - Y * h);

/** The wave as one path. The steps are small where it turns quickly, and it stops where it is finer than the pen. */
const WAVE = [-1, 1].map((side) => {
  const pts: string[] = [];
  for (let u = 2.3; u < 75; u += 0.04) pts.push(`${px(side / u)} ${py(drawn(side / u))}`);
  return `M${pts.join("L")}`;
});

const NAMED = [
  { name: "on the axis", h: 0 },
  { name: "a little above", h: 0.08 },
  { name: "a little below", h: -0.08 },
  { name: "high above", h: 0.34 },
];

/** A line that the reader lifts off the axis, and the number of its crossings with a wave that is infinitely flat at 0. */
export default function Lifted() {
  const svg = useRef<SVGSVGElement>(null);
  const [h, set] = useState(0.2);
  const put = (v: number) => {
    const t = Math.round(clamp(v, -TOP, TOP) * 200) / 200;
    set(Math.abs(t) < LOW ? (Math.abs(t) < LOW / 2 ? 0 : Math.sign(t) * LOW) : t);
  };
  const step = (d: number) => {
    const t = Math.round((h + d * 0.01) * 200) / 200;
    set(Math.abs(t) < LOW - 1e-9 ? (h === 0 ? d * LOW : 0) : clamp(t, -TOP, TOP));
  };
  const at = h ? places(h) : [];
  const n = at.length;
  const side = h > 0 ? "up" : "down";
  return (
    <>
      <p>
        The wave <i>f</i> and a line. Move the line up and down. Close to the axis the wave is far too flat to be seen, so heights are stretched: the height <i>e</i>
        <sup>−1/<i>h</i>²</sup> is drawn at <i>h</i>.
      </p>
      <Choose names={NAMED.map((g) => g.name)} at={NAMED.findIndex((g) => g.h === h)} on={(i) => set(NAMED[i].h)} label="A place for the line" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art lifted" role="group" aria-label={h ? `A wave and a line that crosses it ${n} times.` : "A wave and a line that crosses it infinitely often."}>
          <path className="axis" d={`M8 ${H / 2}H${W - 8}`} />
          {WAVE.map((d, i) => (
            <path key={i} className="wave" d={d} />
          ))}
          <path className="lift" d={`M8 ${py(h)}H${W - 34}`} />
          {at.map((x, i) => (Math.abs(x) < 0.49 ? <circle key={i} className="meet" cx={px(x)} cy={py(h)} r={n > 13 ? 3 : 4.5} /> : null))}
          <Grip svg={svg} x={W - 34} y={py(h)} now={Math.round(h * 100)} min={-40} max={40} says={h ? `${n} crossings` : "infinitely many crossings"} kind="b" label="The line" move={(_, y) => put((H / 2 - y) / Y)} nudge={(d) => step(d)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {h ? (
            <>
              <p className="big">{n === 1 ? "One crossing." : `${n} crossings.`}</p>
              <p>
                The line has moved {side} by about 10<sup>−{zeros(h)}</sup>.
              </p>
              <p>{n === 1 ? "All crests and troughs near 0 are too low to reach it." : `${n === 3 ? "One crest or trough near 0 still reaches it and" : `${(n - 1) / 2} of the crests and troughs near 0 still reach it, and each of them`} is crossed twice. The infinitely many others are too low.`}</p>
            </>
          ) : (
            <>
              <p className="big">Infinitely many crossings.</p>
              <p>The line lies on the axis. It meets the wave at 0 and at all points 1/(π<i>k</i>) with a whole number <i>k</i> ≠ 0. Move it by any amount, however small, and only finitely many are left.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
