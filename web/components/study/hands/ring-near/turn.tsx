"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { dec } from "../numbers";
import "./near.css";

const [W, H, R] = [520, 460, 135];
const [CX, CY] = [W / 2, H / 2];
const f = (v: number) => v.toFixed(1);
/** The point of the circle at t degrees, moved by s along the line at half the angle. */
const along = (t: number, s: number) => {
  const [a, b] = [(t * Math.PI) / 180, (t * Math.PI) / 360];
  return `${f(CX + R * Math.cos(a) + s * Math.cos(b))} ${f(CY - R * Math.sin(a) - s * Math.sin(b))}`;
};
const ARM = 58;

/** The reader carries an arrow around the circle, always on the line at half the angle. */
export default function Turn() {
  const [t, turn] = useState(60);
  const svg = useRef<SVGSVGElement>(null);
  const to = (x: number, y: number) => {
    const angle = (Math.atan2(CY - y, x - CX) * 180) / Math.PI;
    let d = (((angle - t) % 360) + 540) % 360 - 180;
    // At a full turn the arrow stays for a moment, so that it can be compared.
    const next = t + d;
    const whole = Math.round(next / 360) * 360;
    d = Math.abs(next - whole) < 4 ? whole : Math.round(next);
    turn(Math.max(-1080, Math.min(1080, d)));
  };
  const rounds = t / 360;
  const back = Number.isInteger(rounds);
  const flipped = back && Math.abs(rounds) % 2 === 1;
  const trail = [];
  for (let s = 0; Math.abs(s) <= Math.min(360, Math.abs(t)); s += 15) trail.push(t < 0 ? -s : s);
  const [px, py] = along(t, 0).split(" ").map(Number);
  const [c, s] = [Math.cos((t * Math.PI) / 360), Math.sin((t * Math.PI) / 360)];
  const times = Math.abs(rounds);
  return (
    <>
      <p>Carry the arrow once around the circle, and look at it when you are back on the right.</p>
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label={`The arrow after ${dec(rounds)} turns`}>
          <circle cx={CX} cy={CY} r={R} className="rn-circle" />
          {trail.map((a) => (
            <path key={a} className="rn-trail" d={`M${along(a, -ARM)}L${along(a, ARM)}`} />
          ))}
          <path className="rn-line" d={`M${along(t, -ARM - 22)}L${along(t, ARM + 22)}`} />
          <path className="rn-ghost" d={`M${along(0, 0)}L${along(0, ARM + 22)}`} />
          <path className="rn-arrow" d={`M${along(t, 0)}L${along(t, ARM + 22)}`} />
          <circle cx={f(CX + R * Math.cos((t * Math.PI) / 180) + (ARM + 22) * c)} cy={f(CY - R * Math.sin((t * Math.PI) / 180) - (ARM + 22) * s)} r={7} className="rn-tip" />
          <Grip svg={svg} x={px} y={py} now={t} says={`${t} degrees`} kind="a" label="The place on the circle" move={to} nudge={(d) => turn(Math.max(-1080, Math.min(1080, Math.round(t / 15) * 15 + d * 15)))} />
          <text x={CX} y={CY + 6}>
            <tspan fontStyle="italic">t</tspan> = {t < 0 ? `−${-t}` : t}°
          </text>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">
            {!t ? "Here you begin." : flipped ? "The line is back. The arrow points the other way." : back ? `After ${times} turns the arrow is back too.` : times < 1 ? `The line stands at ${dec(t / 2, t % 2 ? 1 : 0)}°, half the angle.` : `${Math.floor(times)} full ${Math.floor(times) === 1 ? "turn" : "turns"} and a part.`}
          </p>
          <p>
            {flipped
              ? "So no arrow can be chosen on each line, never 0, that changes continuously all the way around. Go around once more."
              : back && t
                ? "An even number of turns undoes the change of direction."
                : `The arrow is v = (${dec(c)}, ${dec(s)}). The first column of the matrix is ${dec(c)} times v, the second is ${dec(s)} times v.`}
          </p>
          {t === 180 || t === -180 ? <p>Here the first column is 0. At this place all functions of the ideal of 1 + cos t and sin t are zero.</p> : null}
        </div>
      </div>
    </>
  );
}
