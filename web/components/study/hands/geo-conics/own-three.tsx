"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { view } from "../geo-helly/field";
import { dec } from "../numbers";
import { Dial, Sheet } from "./parts";
import { A, at, B, chain, dist, oval } from "./table";

const RADII = [5.5, 6, 6.5, 7, 7.5];
const v = view(25);

/** Three tangents of the table, one after the other, in a circle around it. */
export default function OwnThree() {
  const [R, size] = useState(7);
  const [t, move] = useState(90);
  const p = chain((t * Math.PI) / 180, R, 3).map((s) => at(s, R, R));
  const gap = dist(p[0], p[3]);
  return (
    <>
      <p>The radius of the circle:</p>
      <Choose names={RADII.map((r) => dec(r, 1))} at={RADII.indexOf(R)} on={(i) => size(RADII[i])} label="The radius of the circle" />
      <Dial id="begin" label="Where to begin" value={t} min={0} max={360} on={move} says={`${t} degrees`} />
      <div className="duo duo--even">
        <Sheet says={`Three tangents in a circle of radius ${R}`}>
          <path className="track track--soft" d={v.d(oval(R, R))} />
          <path className="body" d={v.d(oval(A, B))} />
          <path className="track" d={v.d(p, false)} />
          {gap > 1e-6 && <path className="shy" d={v.d([p[3], p[0]], false)} />}
          {p.slice(1).map((q, i) => (
            <circle key={i} className="crumb" cx={v.x(q)} cy={v.y(q)} r={5} />
          ))}
          <circle className="tick" cx={v.x(p[0])} cy={v.y(p[0])} r={7} />
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <p className="big">{gap < 1e-6 ? "Home after three steps." : "Not home."}</p>
          <p>{gap < 1e-6 ? "Begin somewhere else." : `After three steps you are ${dec(gap, 2)} away from the beginning.`}</p>
        </div>
      </div>
    </>
  );
}
