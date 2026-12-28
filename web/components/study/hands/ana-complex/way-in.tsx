"use client";

import { Choose, kept, Scrub } from "../kit";
import { dec } from "../numbers";
import { HOLES, polar, size, type Point } from "./loops";
import { at, CX, CY, Hold, Plane, Said, through } from "./plane";

const own = kept({ f: 2, way: 60, steps: 20 });
const NAMES = ["sin z/z", <span key="p">cos z/z<sup>3</sup></span>, <span key="e">e<sup>1/z</sup></span>];
const R = 2.7;
/** The whole plane in a disc: the direction stays, and the rim is infinity. */
const press = (w: Point): Point => {
  const r = size(w);
  if (!Number.isFinite(r) || r > 1e9) {
    const big = Math.max(Math.abs(w[0]), Math.abs(w[1]));
    return Number.isFinite(big) && big ? [(R * (w[0] / big)) / Math.hypot(w[0] / big, w[1] / big), (R * (w[1] / big)) / Math.hypot(w[0] / big, w[1] / big)] : [R, 0];
  }
  return [(R * w[0]) / (1 + r), (R * w[1]) / (1 + r)];
};

/** One way into a hole, and what the values do on it. */
export default function WayIn() {
  const { f, way, steps } = own.use();
  const d = steps;
  const f1 = HOLES[f];
  const z = (t: number) => polar(1 / t, way / 360);
  // From |z| = 1 to |z| = 1/d, evenly in 1/|z|.
  const dots = Array.from({ length: 40 * Math.max(1, d - 1) + 1 }, (_, i) => 1 + (i / (40 * Math.max(1, d - 1))) * (d - 1));
  const v = f1(z(d));
  const r = size(v);
  const [digits, power] = r.toExponential(1).split("e");
  const side = Math.cos((way * Math.PI) / 180);
  const says =
    f === 0
      ? ["From here the values go to 1.", "And so they do from every side. With the value 1 at 0 the hole is gone."]
      : f === 1
        ? ["The absolute value goes to infinity.", "And so it does from every side, in the end like 1/|z|³. The direction of the value depends on the way in."]
        : Math.abs(side) < 1e-9
          ? ["The values go round the unit circle for ever.", "Straight from above or from below the absolute value is 1 all the time. On every other straight way it is not so."]
          : side > 0
            ? ["The absolute value goes to infinity.", way ? "On the way the values go round 0 again and again. Now come from the other side." : "From the right on the line the values are positive and grow. Now come from the other side."]
            : ["The values go to 0.", "But 0 is never reached. Now come straight from above, at 90°."];
  return (
    <>
      <p>Choose a function and the direction from which you come to 0: pull the ring, or the number.</p>
      <Choose names={NAMES} at={f} on={(i) => own.set({ f: i })} label="A function with a hole at 0" />
      <div className="duo duo--even">
        <Plane label={`The way in, from the direction of ${way} degrees`}>
          {(svg) => (
            <>
              <path className="axis" d={`M20 ${CY}H440M${CX} 20V324`} />
              <path className="pl-way" d={through([polar(2.6, way / 360), polar(2.6 / d, way / 360)])} />
              <circle className="hole" cx={CX} cy={CY} r={6} />
              <circle className="pl-tip" cx={+at(polar(2.6 / d, way / 360)).split(" ")[0]} cy={+at(polar(2.6 / d, way / 360)).split(" ")[1]} r={5} />
              <Hold svg={svg} p={polar(2.6, way / 360)} step={1e-4} turn={5} kind="b" keep={(p) => polar(2.6, Math.round((Math.atan2(p[1], p[0]) * 36) / Math.PI) / 72)} set={(p) => own.set({ way: (Math.round((Math.atan2(p[1], p[0]) * 36) / Math.PI) * 5 + 360) % 360 })} label="Direction of the way in" />
            </>
          )}
        </Plane>
        <Plane label="The values on this way, in a disc whose rim is infinity" still>
          {() => (
            <>
              <circle className="pl-fill" cx={CX} cy={CY} r={R * 54} />
              <circle className="pl-thin" cx={CX} cy={CY} r={R * 54} />
              <circle className="guide" cx={CX} cy={CY} r={(R * 54) / 2} />
              <path className="pl-dog" d={through(dots.map((t) => press(f1(z(t)))))} />
              <circle className="pl-post" cx={CX} cy={CY} r={3} />
              <circle className="pl-ring" cx={+at(press(v)).split(" ")[0]} cy={+at(press(v)).split(" ")[1]} r={6} />
            </>
          )}
        </Plane>
      </div>
      <Said tall="9em">
        <p>
          Direction <Scrub value={way} min={0} max={355} step={5} px={8} label="Direction in degrees" show={(w) => `${w}°`} on={(w) => own.set({ way: w })} />, distance 1/<Scrub value={steps} min={1} max={60} px={8} label="One over the distance" on={(s) => own.set({ steps: s })} /> from 0. There the value has about the size {r > 1e6 || r < 1e-3 ? <>{dec(+digits, 1)} · 10<sup>{dec(+power, 0)}</sup></> : dec(r, r < 100 ? 3 : 0)}.
        </p>
        <p className="big">{says[0]}</p>
        <p>{says[1]}</p>
      </Said>
      <p className="lab">The second drawing shows the values on the way in. The whole plane is pressed into a disc: the rim is infinity, the dotted circle has the radius 1.</p>
    </>
  );
}
