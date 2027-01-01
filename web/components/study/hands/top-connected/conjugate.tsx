"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { about, same, seen, unit, type V } from "./axes";
import "./conjugate.css";

const [CX, CY, R] = [320, 170, 140];
const at = (v: V) => {
  const [x, y, z] = seen(v);
  return { x: CX + R * x, y: CY - R * y, front: z >= 0 };
};
const minus = ([x, y, z]: V): V => [-x, -y, -z];
const ring = (f: (t: number) => V, front: boolean) => {
  let d = "";
  let on = false;
  for (let t = 0; t <= 360; t += 3) {
    const p = at(f(t));
    if (p.front === front) d += `${on ? "L" : "M"}${p.x.toFixed(1)} ${p.y.toFixed(1)}`;
    on = p.front === front;
  }
  return d;
};
const TILTS = [
  { name: "slanted", up: 35 },
  { name: "level", up: 0 },
  { name: "upright", up: 90 },
];

function Axis({ u, k, name }: { u: V; k: string; name: string }) {
  const [p, q] = [at(u), at(minus(u))];
  const far = 1.16;
  return (
    <>
      <path className={`shaft ${k}`} d={`M${CX + (p.x - CX) * far} ${CY + (p.y - CY) * far}L${CX + (q.x - CX) * far} ${CY + (q.y - CY) * far}`} />
      <circle className={`pole ${k}`} cx={p.x} cy={p.y} r={p.front ? 7 : 4.5} />
      <circle className={`pole ${k}`} cx={q.x} cy={q.y} r={q.front ? 7 : 4.5} />
      <text className="cap" x={CX + (p.x - CX) * 1.12 + 14 * Math.sign(p.x - CX)} y={CY + (p.y - CY) * 1.12 - 14}>
        {name}
      </text>
    </>
  );
}

/** A rotation n about a line, and g n g⁻¹ while g turns about the upright line. */
export default function Conjugate() {
  const [tilt, lean] = useState(0);
  const [n, setN] = useState(120);
  const [g, setG] = useState(110);
  const u = unit(TILTS[tilt].up, -80);
  const w = about(u, g);
  const still = n % 360 === 0;
  // Of the rotations that do something, only a half turn stays the same when its axis is reversed.
  const line = same(u, w);
  const back = line && u[0] * w[0] + u[1] * w[1] + u[2] * w[2] < 0;
  const equal = still || (line && (!back || n === 180));
  return (
    <>
      <p>
        The rotation n turns through <Scrub value={n} min={0} max={180} step={10} px={8} label="Angle of n" on={setN} />° about its axis. The rotation g turns through <Scrub value={g} min={0} max={360} step={5} px={5} label="Angle of g" on={setG} />° about the upright line.
      </p>
      <Choose names={TILTS.map((t) => t.name)} at={tilt} on={lean} label="The axis of n" />
      <div className="duo">
        <svg viewBox="60 -10 520 360" className="art globe" role="img" aria-label={still ? "A sphere. Both rotations do nothing, and no axis is singled out." : line ? "A sphere with one axis, on which both n and g n g inverse turn" : "A sphere with the axis of n and the axis of g n g inverse"}>
          <circle className="ball" cx={CX} cy={CY} r={R} />
          <path className="thin" d={ring((t) => unit(0, t), true)} />
          <path className="thin thin--back" d={ring((t) => unit(0, t), false)} />
          {tilt !== 2 && <path className="way" d={ring((t) => about(u, t), true)} />}
          {tilt !== 2 && <path className="way way--back" d={ring((t) => about(u, t), false)} />}
          {!still && <Axis u={u} k="of-n" name="n" />}
          {!still && !line && <Axis u={w} k="of-c" name="gng⁻¹" />}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{still ? "n does nothing, and so does gng⁻¹." : equal ? "Here gng⁻¹ = n." : "gng⁻¹ is another rotation."}</p>
          <p>
            {still
              ? "Among all rotations of space it is the only one that no rotation can move."
              : tilt === 2
                ? "Every g that you can choose here turns about the axis of n, so n stays. A quarter turn about a level line would move it. To see an n that moves, choose the slanted axis and let g turn through 90°."
                : equal
                  ? g % 360 === 0
                    ? "This g does nothing. Turn it a little, and the axis begins to move."
                    : "The axis has come back to its old line, on the other end. A half turn is the same from both ends. On the way here it was elsewhere."
                  : line
                    ? "The axis lies on its old line, but its ends are exchanged. So it turns the other way round."
                    : `It turns through ${n}° about the orange axis. While g grows, this axis moves gradually along the circle, and all these rotations belong to every normal subgroup that contains n.`}
          </p>
        </div>
      </div>
    </>
  );
}
