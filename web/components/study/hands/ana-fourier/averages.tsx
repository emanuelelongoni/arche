"use client";

import { kept, Scrub } from "../kit";
import { dec } from "../numbers";
import { Begin, drawn, FLAT, HILL, path, Pull, py, ROUGH, Say, STEEP, W } from "./parts";
import { constant, fejer, shares, sum, value } from "./waves";

const own = kept({ h: STEEP.h, N: 6 });
const GRID = Array.from({ length: 480 }, (_, i) => i / 480);

/** A partial sum beside the average of the partial sums before it. */
export default function Averages() {
  const { h, N } = own.use();
  const c = shares(h, N);
  const [s, t] = [(x: number) => sum(c, x), (x: number) => sum(c, x, fejer(N))];
  const [lo, hi] = [Math.min(...h), Math.max(...h)];
  const far = (g: (x: number) => number) => Math.max(...GRID.map((x) => Math.abs(g(x) - value(h, x))));
  const [ds, dt] = [far(s), far(t)];
  const values = GRID.map(s);
  const out = Math.max(Math.max(...values) - hi, lo - Math.min(...values));
  return (
    <>
      <p>Draw a continuous function, and compare the partial sum with the average. Or begin with</p>
      <Begin given={[STEEP, HILL, ROUGH, FLAT]} h={h} set={(x) => own.set({ h: x })} />
      <div className="duo">
        <Pull h={h} set={(x) => own.set({ h: x })} label={`Your function, its partial sum with N = ${N}, and the average`}>
          <path className="wv-edge" d={`M14 ${py(hi)}H${W - 14}M14 ${py(lo)}H${W - 14}`} />
          <path className="wv-f" d={drawn(h)} />
          <path className="wv-s" d={path(s)} />
          <path className="wv-t" d={path(t)} />
        </Pull>
        <Say tall="17em">
          <p>
            <i>N</i> = <Scrub value={N} min={1} max={40} px={10} label="N" on={(n) => own.set({ N: n })} />
          </p>
          <p className="big">
            <span className="wv-key" style={{ "--key": "var(--other)" } as React.CSSProperties} />
            {constant(h) ? "The partial sum is the constant itself." : out > 1e-9 ? `The partial sum leaves the strip, at the places calculated here by up to ${out < 0.0005 ? out.toFixed(1 - Math.floor(Math.log10(out))) : dec(out, 3)}.` : "At the places calculated here the partial sum stays in the strip."}
          </p>
          <p className="big">
            <span className="wv-key" style={{ "--key": "var(--canopy)" } as React.CSSProperties} />
            {constant(h) ? "And so is the average." : "The average cannot leave it."}
          </p>
          {!constant(h) && (
            <p>
              Largest distance from your function: about {dec(ds, 3)} for the partial sum, about {dec(dt, 3)} for the average.{" "}
              {ds < dt - 0.0005 ? "With this N the average is farther away. What it offers is something else: it comes back for every continuous function." : dt < ds - 0.0005 ? "With this N the average is nearer." : ""}
            </p>
          )}
        </Say>
      </div>
      <p className="lab">The strip between the dotted lines goes from the lowest to the highest value of your function. Distances are calculated at {GRID.length} places of the round.</p>
    </>
  );
}
