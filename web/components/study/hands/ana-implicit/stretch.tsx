"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { bend } from "./joints";

const ONE = 210;
/** The same pull at a stretched arm and at a bent one, with parts of 25 centimetres. */
export default function Stretch() {
  const [mm, setMm] = useState(1);
  const pull = mm / 250;
  const rows = [
    { name: "a stretched arm", b: 0 },
    { name: "a right angle", b: Math.PI / 2 },
  ].map((r) => ({ ...r, more: bend(r.b, pull) }));
  return (
    <>
      <p>
        Pull the hand <Scrub value={mm} min={0} max={50} px={10} label="How far the hand is pulled back, in millimetres" show={(v) => `${v} mm`} on={setMm} /> towards the shoulder.
      </p>
      <svg viewBox="0 0 960 250" className="art" role="img" aria-label="A stretched arm and an arm bent at a right angle, before and after the pull">
        {rows.map((r, i) => {
          const [ox, oy] = [30 + i * 510, 215];
          const arm = (b: number) => {
            const d = 2 * Math.cos(b / 2);
            return `M${ox} ${oy}L${round(ox + (ONE * d) / 2)} ${round(oy - ONE * Math.sin(b / 2))}L${round(ox + ONE * d)} ${oy}`;
          };
          return (
            <g key={r.name}>
              <path className="rl-thin" d={arm(r.b)} />
              <path className="rl-a" d={arm(r.b + (r.more * Math.PI) / 180)} style={{ strokeWidth: 5 }} />
              <circle className="rl-open" cx={ox} cy={oy} r={6} />
            </g>
          );
        })}
      </svg>
      <Said tall="5em">
        <p className="big">
          The stretched arm bends by {rows[0].more.toFixed(1)}°, the bent one by {rows[1].more.toFixed(1)}°.
        </p>
        <p>{mm === 0 ? "Begin with one millimetre." : mm >= 4 ? "For four times the distance the stretched arm needs only about twice the angle, the bent one about four times, as long as the distances are small." : "The first millimetre is the most expensive one for the stretched arm."}</p>
      </Said>
      <p className="lab">Upper arm and forearm are 25 centimetres long. The shoulder turns as well, so that the hand stays on the line.</p>
    </>
  );
}
