"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { centroid, circumcentre, far, incentre, orthocentre, unit, type P, type T } from "./plane";
import { seen } from "./seen";
import "../geo-helly/helly.css";
import "../geo-conics/conics.css";
import "./triangle.css";

const RULES: [string, (t: T) => P][] = [["centroid", centroid], ["circumcentre", circumcentre], ["orthocentre", orthocentre], ["incentre", incentre]];
/** With 53 the circumcircle and the four centres stay in the picture for all positions of the two dials. */
const v = seen(53, [0, 0]);
const START: T = [unit(90), unit(210), unit(330)];

/** An equilateral triangle that is stretched: the image of its centre, and the centre of its image. */
export default function OwnStretch() {
  const [k, choose] = useState(1);
  const [wide, pull] = useState(1.6);
  const [slant, lean] = useState(0.6);
  const f = (p: P): P => [wide * p[0] + slant * p[1], p[1] * 1.15];
  const t = START.map(f) as unknown as T;
  const [image, own] = [f([0, 0]), RULES[k][1](t)];
  const gone = far(image, own);
  const name = RULES[k][0];
  const ring = Array.from({ length: 73 }, (_, i) => f(unit(5 * i)));
  const same = gone < 1e-6;
  const similar = Math.abs(slant) < 1e-9 && Math.abs(wide - 1.15) < 1e-9;
  const says = same
    ? k === 0
      ? "The centroid went along with the map, as it always does."
      : similar
        ? "This triangle is equilateral again, only larger. Nothing can separate the two points."
        : "In this position the two points agree."
    : `The old centre was carried to the full dot. The ${name} of the new triangle is the ring, ${dec(gone, 2)} away.`;
  return (
    <>
      <Choose names={RULES.map((r) => r[0])} at={k} on={choose} label="The rule" />
      <Dial id="wide" label="Pull it wide" value={wide} min={0.55} max={2.2} step={0.05} on={pull} says={dec(wide, 2)} />
      <Dial id="slant" label="Push it over" value={slant} min={-1.4} max={1.4} step={0.1} on={lean} says={dec(slant, 1)} />
      <div className="duo duo--even">
        <Sheet says={says}>
          <path className="hair hair--dash" d={v.d(ring)} />
          <path className="body" d={v.d(t)} />
          <path className="tri-side" d={v.d(t)} />
          {k === 1 && far(own, t[0]) < 9 && <circle className="against" cx={v.x(own)} cy={v.y(own)} r={far(own, t[0]) * v.s} />}
          <circle className="crumb" cx={v.x(image)} cy={v.y(image)} r={5.5} />
          <circle className="against" cx={v.x(own)} cy={v.y(own)} r={9} />
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <p>{says}</p>
          <p>The dashed curve is the image of the circle through the corners. The old centre has become its centre.</p>
        </div>
      </div>
    </>
  );
}
