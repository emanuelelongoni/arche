"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { poles, SOLIDS, view } from "./space";
import "./centres.css";

const ALL = SOLIDS.map((s) => poles(s.turns));
const at = (v: number) => (150 + 118 * v).toFixed(1);
const down = (v: number) => (150 - 118 * v).toFixed(1);

/** A solid in a glass ball, with a pin at each point of the surface that some rotation of the solid other than the identity leaves alone. */
export default function Poles() {
  const [i, go] = useState(0);
  const [turned, spin] = useState(25);
  const s = SOLIDS[i];
  const kinds = ALL[i];
  const n = s.turns.length;
  const far = Math.max(...s.corners.map((c) => Math.hypot(...c)));
  const see = s.corners.map((c) => view([c[0] / far, c[1] / far, c[2] / far], turned));
  const dots = kinds.flatMap((k, j) => k.at.map((p) => ({ j, p: view(p, turned) }))).sort((a, b) => a.p[2] - b.p[2]);
  const total = kinds.reduce((t, k) => t + k.at.length, 0);
  return (
    <>
      <Choose names={SOLIDS.map((x) => x.name)} at={i} on={go} label="Solid" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square ball" role="img" aria-label={`${s.name} in a ball with ${total} poles`}>
          <circle className="shell" cx={150} cy={150} r={118} />
          {s.edges.map(([a, b]) => (
            <path key={`${a} ${b}`} d={`M${at(see[a][0])} ${down(see[a][1])}L${at(see[b][0])} ${down(see[b][1])}`} />
          ))}
          {dots.map(({ j, p }, m) => (
            <circle key={m} className={`pole kind-${j}`} data-back={p[2] < -1e-9 ? "" : undefined} cx={at(p[0])} cy={down(p[1])} r={7} />
          ))}
        </svg>
        <div>
          <p>
            Seen after a turn by <Scrub value={turned} min={0} max={90} step={5} label="Turn of the view" show={(v) => `${v}°`} on={spin} />
          </p>
          <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
            <ul className="poles-list">
              {kinds.map((k, j) => (
                <li key={j}>
                  <svg viewBox="0 0 18 18" aria-hidden="true">
                    <circle className={`kind-${j}`} cx={9} cy={9} r={7} />
                  </svg>
                  <span>
                    {k.at.length} {k.at.length === 1 ? "pole" : "poles"}, each left alone by {k.order} elements
                  </span>
                </li>
              ))}
            </ul>
            <p>
              By poles there are {kinds.map((k) => `${k.at.length} · ${k.order - 1}`).join(" + ")} = {kinds.reduce((t, k) => t + k.at.length * (k.order - 1), 0)} pairs. By rotations there are 2 · {n - 1} = {2 * (n - 1)}.
            </p>
            <p>
              {n} rotations and {total} poles. {total === n + 2 ? "Two more." : "Not two more."}
            </p>
          </div>
        </div>
      </div>
    </>
  );
}
