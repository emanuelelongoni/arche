"use client";

import { useState } from "react";
import { Field } from "../geo-helly/field";
import { Dial, Sheet } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { unit } from "../geo-triangle/plane";
import { seen } from "../geo-triangle/seen";
import "../geo-triangle/triangle.css";
import { add, by, conj, moved, type Matrix, type P, type Z } from "./round";

const v = seen(50);
const O: P = [0, 0];
const E: P = [1, 0];
const m = (...x: P[]) => x as unknown as Matrix;
const MAPS: { name: string; f: (z: Z) => Z; good: boolean; says: string }[] = [
  { name: "1/z", f: (z) => moved(m(O, E, E, O), z), good: true, says: "0 and ∞ are exchanged, and 1 stays." },
  { name: "(1+z)/(1−z)", f: (z) => moved(m(E, E, [-1, 0], E), z), good: true, says: "0 goes to 1, 1 to ∞, and ∞ to −1." },
  { name: "mirror", f: (z) => z && conj(z), good: true, says: "0, 1 and ∞ stay in their places." },
  { name: "x + 2yi", f: (z) => z && [z[0], 2 * z[1]], good: false, says: "0, 1 and ∞ stay in their places, and lines go to lines." },
  { name: "slanted", f: (z) => z && [z[0] + z[1], z[1]], good: false, says: "0, 1 and ∞ stay in their places, and lines go to lines." },
];
const near = (z: Z): z is P => !!z && Math.abs(z[0]) < 60 && Math.abs(z[1]) < 60;
const STEPS = Array.from({ length: 361 }, (_, i) => i);
const LINES = [-3, -2, -1, 0, 1, 2, 3];
function pieces(points: Z[]) {
  const out: P[][] = [[]];
  for (const z of points) near(z) ? out[out.length - 1].push(z) : out[out.length - 1].length && out.push([]);
  return out.filter((x) => x.length > 1).map((x) => v.d(x, false)).join("");
}

/** A net and a circle that can be moved, and their images under five maps. */
export default function OwnMoved() {
  const [i, choose] = useState(0);
  const [c, put] = useState<P>([1, 1]);
  const [s, size] = useState(1);
  const { f, good, says } = MAPS[i];
  const net = LINES.flatMap((k) => [0, 1].map((side) => STEPS.map((j): P => { const t = Math.tan(((j - 180) / 180) * 1.5) * 2; return side ? [k, t] : [t, k]; })));
  const ring = STEPS.map((j) => add(c, by(s, unit(j))));
  return (
    <>
      <Choose names={MAPS.map((x) => x.name)} at={i} on={choose} label="The map" />
      <Dial id="moved-size" label={<>Radius {dec(s, 2)}</>} value={s} min={0.25} max={2.5} step={0.25} on={size} says={dec(s, 2)} />
      <div className="duo duo--even">
        <Field v={v} points={[c]} names="a" step={0.25} move={(_, q) => put(q)} says="A net of squares and a circle that can be moved">
          {net.map((x, j) => <path key={j} className="hair" d={pieces(x)} />)}
          <path className="against" d={pieces(ring)} />
        </Field>
        <Sheet says="The images of the net and of the circle">
          {net.map((x, j) => <path key={j} className="hair" d={pieces([null, ...x, null].map(f))} />)}
          <path className="against" d={pieces(ring.map(f))} />
        </Sheet>
      </div>
      <div className="duo__say" aria-live="polite">
        <p>{says}</p>
        <p>{good ? (i < 2 ? "Every circle and every line goes to a circle or a line. Pull the circle over the point that goes to ∞, and the image opens to a line." : "Every circle goes to a circle of the same size, and every line to a line.") : "The image of the circle is not a circle: its horizontal diameter has kept its length, and the upright one has become longer. So this map is not on the list."}</p>
      </div>
    </>
  );
}
