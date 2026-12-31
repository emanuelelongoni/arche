"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import type { P } from "../geo-triangle/plane";
import "../geo-triangle/triangle.css";
import { ellipse, inside } from "./road";

const v = seen(62);
const all = Array.from({ length: 361 }, (_, k) => (k * Math.PI) / 180);
const STAR = all.map((t) => ellipse(t).centre), BORDER = all.map((t) => ellipse(t).at);
/** The park, one lane inside, the star of the centres and the string. */
export default function OwnStar() {
  const [d, far] = useState(80);
  const [g, go] = useState(60);
  const t = (g * Math.PI) / 180, { at, rho, centre } = ellipse(t);
  const wound = all.filter((x) => (g <= 90 ? x >= t && x <= Math.PI / 2 : x <= t && x >= Math.PI / 2)).map((x) => ellipse(x).centre);
  return (
    <>
      <Dial id="star-d" label={<>The lane {d} m along the inward normals</>} value={d} min={0} max={400} step={5} on={far} says={`${d} metres`} />
      <Dial id="star-t" label="Walk along the northern border" value={g} min={0} max={180} step={2} on={go} says={`place ${g} of 180`} />
      <div className="duo duo--even">
        <Sheet says="An ellipse, the lane along its inward normals, the star of the centres, and a string">
          <path className="tri-side" d={v.d(BORDER)} />
          <path className="hair" d={v.d(STAR)} />
          <path className="with" d={v.d(all.map((x) => inside(x, d / 100)))} />
          <path className="against" d={v.d(g <= 90 ? [at, centre, ...wound] : [at, centre, ...wound.reverse()], false)} />
          <circle className="tick" cx={v.x(at)} cy={v.y(at)} r={6} />
          <circle className="crumb" cx={v.x(centre)} cy={v.y(centre)} r={5} />
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <p>{d < 50 ? "This lane stops nowhere. It is an oval." : d === 50 ? "This lane stops for the first time, at two tips of the star. It has no sharp point yet." : d < 400 ? "This lane stops at four points of the star, and between them it leads backwards in two places." : "This lane stops at the northern and the southern tip of the star, and leads backwards everywhere else."}</p>
          <p>At your place the border bends with the radius {dec(100 * rho, 0)} m. This is the free part of a string of 400 m that is fixed at the southern tip. {dec(400 - 100 * rho, 0)} m lie along the star.</p>
        </div>
      </div>
    </>
  );
}
