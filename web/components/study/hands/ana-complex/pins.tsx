"use client";

import { Choose, kept } from "../kit";
import { dec } from "../numbers";
import { highest, polar, product, size, type Point } from "./loops";
import { at, CX, CY, Hold, Plane, Said } from "./plane";

const ONE = 108;
const own = kept({ pins: [7, 108, 198, 0, 0, 0].map((d) => d / 360), n: 3, z: [0.3, -0.4] as Point });
const EDGE = Array.from({ length: 120 }, (_, i) => i / 120);
const onEdge = ([x, y]: Point): Point => polar(1, Math.round((Math.atan2(y, x) / (2 * Math.PI)) * 360) / 360);

/** Pins in the edge of a table, and the product of the distances to them. */
export default function Pins() {
  const { pins, n, z } = own.use();
  const now = pins.slice(0, n);
  const all = now.map((t) => polar(1, t));
  const f = (p: Point) => size(product(all, p));
  const [top, most] = highest(now);
  const long = 42 / 2 ** n;
  const even = Math.abs(most - 2) < 1e-6;
  const put = (i: number, t: number) => own.set({ pins: pins.map((o, j) => (j === i ? t : o)) });
  return (
    <>
      <p>Pull the pins along the edge, and try to keep the product small everywhere. The ring is a point of the table.</p>
      <Choose names={[1, 2, 3, 4, 5, 6].map((k) => (k === 1 ? "1 pin" : `${k} pins`))} at={n - 1} on={(i) => own.set({ n: i + 1 })} label="How many pins" />
      <div className="duo">
        <Plane label={`A round table with ${n} pins`}>
          {(svg) => (
            <>
              <circle className="pl-fill" cx={CX} cy={CY} r={ONE} />
              <circle className="pl-thin" cx={CX} cy={CY} r={ONE} />
              <path className="pl-dog" d={EDGE.map((t) => `M${at(polar(1, t), ONE)}L${at(polar(1 + (f(polar(1, t)) * long) / ONE, t), ONE)}`).join("")} />
              <path className="pl-ray" d={`M${at(polar(1, top), ONE)}L${at(polar(1 + (most * long) / ONE, top), ONE)}`} strokeWidth={4} />
              {all.map((p, i) => (
                <Hold key={i} svg={svg} p={p} one={ONE} turn={1} step={1e-4} keep={onEdge} set={([x, y]) => put(i, Math.atan2(y, x) / (2 * Math.PI))} label={`Pin ${i + 1}`} />
              ))}
              <Hold svg={svg} p={z} one={ONE} reach={0.95} step={0.05} kind="b" keep={(p) => (size(p) > 0.95 ? polar(0.95, Math.atan2(p[1], p[0]) / (2 * Math.PI)) : p)} set={(p) => own.set({ z: p })} label="A point of the table" />
            </>
          )}
        </Plane>
        <Said tall="13em">
          <p className="big">The largest product on the edge is {dec(most, 3)}.</p>
          <p>
            In the centre the product is 1, wherever the pins are. At your point it is {dec(f(z), 3)}
            {Number(f(z).toFixed(3)) > 1 ? ", more than in the centre, but less than somewhere on the edge" : ""}.
          </p>
          <p>{even ? "The largest product on the edge is 2, and with this number of pins nobody can do better." : most < 2.05 ? "Very close to 2. Can you still get lower?" : "Can you get it below 2?"}</p>
          <p className="hands__acts">
            <button type="button" className="drill__link" onClick={() => own.set({ pins: pins.map((o, i) => (i < n ? now[0] + i / n : o)) })}>
              Divide the edge evenly
            </button>
          </p>
        </Said>
      </div>
      <p className="lab">The strokes show the product at the points of the edge, for this number of pins at one scale. The dark one is the longest.</p>
    </>
  );
}
