"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { dec } from "../numbers";
import "../geo-helly/helly.css";
import "../geo-conics/conics.css";
import "./triangle.css";

import { add, by, dot, far, foot, incentre, len, sub, walked, type P } from "./plane";
import { seen } from "./seen";

const v = seen(78, [0, 0]);

/** The corner a walks around the circle, and the point goes along without a jump. */
export default function OwnWalk() {
  const [t, walk] = useState(0);
  const { corners: ps, j } = walked(t);
  const [a, b, c] = ps;
  const path: P[] = [];
  for (let x = 0; x <= t; x += 5) path.push(walked(x).j);
  const none = far(a, b) < 1e-9 || far(a, c) < 1e-9;
  const i = none ? j : incentre(ps);
  // The middle of i and the excentre opposite to a corner is on the circle, on the line through the corner.
  const other = (p: P): P => { const u = sub(i, p); return sub(by(2, add(p, by((-2 * dot(p, u)) / dot(u, u), u))), i); };
  const which = none ? -2 : far(i, j) < 1e-6 ? -1 : ps.findIndex((p) => far(other(p), j) < 1e-6);
  const says = which === -2 ? "The corner a is at another corner. For a moment there is no triangle." : which === -1 ? "The point is the incentre." : `The point is the excentre opposite to ${"abc"[which]}.`;
  const lines = [[a, b], [b, c], [c, a]] as const;
  const r = far(j, foot(j, b, c));
  return (
    <div className="duo duo--even">
      <Sheet says={none ? says : `A triangle on a circle, a point and a circle around it that touches the three side lines. ${says}`}>
        <circle className="hair" cx={v.x([0, 0])} cy={v.y([0, 0])} r={v.s} />
        {lines.map(([p, q], k) => { const u = sub(q, p); return len(u) > 1e-9 && <path key={k} className="hair hair--dash" d={v.d([add(p, by(-9 / len(u), u)), add(p, by(9 / len(u), u))], false)} />; })}
        <path className="tri-side" d={v.d(ps)} />
        <path className="against" d={v.d(path, false)} />
        {!none && <circle className="with" cx={v.x(j)} cy={v.y(j)} r={r * v.s} />}
        <circle className="spot" cx={v.x(j)} cy={v.y(j)} r={5} />
        {ps.map((p, k) => <text key={k} className="mark" x={v.x(by(1.14, p))} y={v.y(by(1.14, p)) + 5}>{"abc"[k]}</text>)}
      </Sheet>
      <div className="duo__say" aria-live="polite">
        <Dial id="walk-a" label={<>The corner a has walked {t}°</>} value={t} min={0} max={720} step={5} on={walk} says={`${t} degrees`} />
        <p>{says}</p>
        <p>{t === 0 ? "Let a walk around the circle." : t < 360 ? "The point moves without a jump." : t === 360 ? "The triangle is the old one again, and the point is another one." : t < 720 ? "This is the second round." : "After two rounds the point is back."}</p>
      </div>
    </div>
  );
}
