"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { view } from "../geo-helly/field";
import { dec } from "../numbers";
import { Dial, Sheet } from "./parts";
import { A, at, B, chain, dist, marks, oval, part } from "./table";

const SIX = Math.sqrt((25 + 2 * Math.sqrt(193)) / 3);
const RADII = [7, 5, SIX, 6];

/** A chain of tangents of the table in a circle, and marks at equal steps of the measure that it keeps. */
export default function OwnChain() {
  const [R, size] = useState(7);
  const [n, go] = useState(3);
  const [t, move] = useState(70);
  const [measure, see] = useState(false);
  const v = view(182 / R);
  const a = chain((t * Math.PI) / 180, R, n);
  const p = a.map((s) => at(s, R, R));
  const home = dist(p[0], p[n]) < 1e-5;
  const rounds = Math.round((a[n] - a[0]) / (2 * Math.PI));
  return (
    <>
      <p>The radius of the circle:</p>
      <Choose names={["7", "5", "≈ 4.1946", "6"]} at={RADII.indexOf(R)} on={(i) => size(RADII[i])} label="The radius of the circle" />
      <Dial id="steps" label={`${n} ${n === 1 ? "step" : "steps"}`} value={n} min={1} max={40} on={go} />
      <Dial id="first" label="Where to begin" value={t} min={0} max={360} on={move} says={`${t} degrees`} />
      <div className="lamps"><label>
        <input type="checkbox" checked={measure} onChange={(e) => see(e.target.checked)} />{" "}Show 24 marks at equal steps of the new measure
      </label></div>
      <div className="duo duo--even">
        <Sheet says={`A chain of ${n} tangents`}>
          <path className="track track--soft" d={v.d(oval(R, R))} />
          <path className="body" d={v.d(oval(A, B))} />
          <path className="track" style={n > 12 ? { strokeWidth: 1 } : undefined} d={v.d(p, false)} />
          {measure &&
            marks(a[0], R, 24).map((s, i) => (
              <path key={i} className="shy" d={v.d([at(s, R * 0.97, R * 0.97), at(s, R * 1.05, R * 1.05)], false)} />
            ))}
          {p.slice(1).map((q, i) => (
            <circle key={i} className="crumb" cx={v.x(q)} cy={v.y(q)} r={4.5} />
          ))}
          <circle className="tick" cx={v.x(p[0])} cy={v.y(p[0])} r={7} />
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <p className="big">{home ? `Home after ${n} steps.` : "Not home."}</p>
          <p>{home ? `The chain has gone around ${rounds === 1 ? "once" : rounds === 2 ? "twice" : `${rounds} times`}.` : "Go on, or begin somewhere else."}</p>
          {measure && <p>In the new measure each step is {R === 6 ? "about " : ""}{dec(24 * part(R), 2)} marks long, wherever it begins.</p>}
        </div>
      </div>
    </>
  );
}
