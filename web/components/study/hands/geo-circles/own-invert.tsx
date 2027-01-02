"use client";

import { useState } from "react";
import { Field } from "../geo-helly/field";
import { Dial } from "../geo-conics/parts";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import "../geo-triangle/triangle.css";
import { centre, circle, len, radius, sent, straight, trace, turnIn, type P } from "./round";

const v = seen(40);
const r = 2;

/** A circle and its image under an inversion. */
export default function OwnInvert() {
  const [c, put] = useState<P>([2.5, 1]);
  const [s, size] = useState(1);
  const k = circle(c, s);
  const image = turnIn(circle([0, 0], r), k);
  const flat = straight(image);
  const d = len(c);
  const p = d > 0.01 ? sent(c, [0, 0], r) : null;
  return (
    <>
      <Dial id="invert-size" label={<>Radius {dec(s, 2)}</>} value={s} min={0.25} max={3} step={0.25} on={size} says={dec(s, 2)} />
      <div className="duo duo--even">
        <Field v={v} points={[c]} names="a" step={0.25} move={(_, q) => put(q)} says="A circle that can be moved, the circle of inversion and the image">
          <path className="hair hair--dash" d={trace(v, circle([0, 0], r))} />
          <circle className="crumb" cx={v.x([0, 0])} cy={v.y([0, 0])} r={2.6} />
          <path className="with" d={trace(v, k)} />
          <path className="against" d={trace(v, image)} />
          {p && <circle className="spot" cx={v.x(p)} cy={v.y(p)} r={4.5} />}
        </Field>
        <div className="duo__say" aria-live="polite">
          <p>The dashed circle has the radius 2. The other two are a circle and its image.</p>
          <p>{flat ? "The circle goes through the centre of the inversion. Its image is a line." : `The image has about the radius ${dec(radius(image), 2)}, and its centre is at about the distance ${dec(len(centre(image)), 2)} from the middle.`}</p>
          <p>{p ? `The small ring is the image of the point a. It is at about the distance ${dec(len(p), 2)} from the middle.` : "The point a is the centre of the inversion. Its image is ∞."}{!flat && p ? " It is not the centre of the image." : ""}</p>
          {!flat && <p>From a circle to its image the radius gets about the factor {dec(radius(image) / s, 3)}{d > 0.01 ? `, and the distance of the centre the factor ${dec(len(centre(image)) / d, 3)}` : ""}.</p>}
        </div>
      </div>
    </>
  );
}
