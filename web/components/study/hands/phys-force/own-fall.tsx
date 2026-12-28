"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { BODIES, G, air } from "./falls";
import "./falls.css";

const NAMES = Object.keys(BODIES) as (keyof typeof BODIES)[];
/** Both scales go by powers of ten: to the right the way in lengths ℓ, upwards the speed in final speeds W. */
const [L, U, ONE, V] = [14, 60, 110, 95];
const [LEFT, RIGHT] = [-3.4, 3.8];
const X = (e: number) => L + (e - LEFT) * U;
const Y = (e: number) => ONE - e * V;
const [LOW, HIGH] = [0.1, 1000];
/** Two digits are enough for a height. */
const two = (h: number) => Number(clamp(h, LOW, HIGH).toPrecision(2));
const said = (v: number) => (v >= 100 ? dec(v, 0) : v >= 10 ? dec(v, 1) : dec(v));
const metres = (h: number) => (h < 1 ? `${Math.round(h * 100)} centimetres` : h === 1 ? "1 metre" : `${h} metres`);

/** One body and one height: whether the air may be left out. */
export default function OwnFall() {
  const [{ body, h }, put] = useState<{ body: keyof typeof BODIES; h: number }>({ body: "tennis", h: 2 });
  const svg = useRef<SVGSVGElement>(null);
  const { l, name } = BODIES[body];
  const setH = (v: number) => put({ body, h: two(v) });
  const e = Math.log10(h / l);
  const { free, t, lost, part, speed } = air(l, h);
  const fast = G * free;
  const points = Array.from({ length: 145 }, (_, i) => LEFT + ((RIGHT - LEFT) * i) / 144);
  const curve = points.map((x) => `${X(x).toFixed(1)} ${Y(Math.log10(-Math.expm1(-2 * 10 ** x)) / 2).toFixed(1)}`).join("L");
  const off = 1 - free / t;
  const verdict = off < 0.01 ? "Here you may leave the air out: it costs less than one percent of the time." : part > 0.99 ? "Here it arrives almost at its final speed." : "Here you must reckon with the air, and with the beginning too.";
  /** As many digits as it takes to tell the two times apart. */
  const tell = (s: number) => (said(t) !== said(free) || off < 0.01 ? said(s) : dec(s, dec(t, 3) !== dec(free, 3) ? 3 : 4));
  const ratio = h / l;
  const times = ratio >= 1 ? `${Number(ratio.toPrecision(3))} times ℓ` : `${ratio < 0.01 ? dec(ratio, 4) : dec(ratio, 2)} of ℓ`;
  return (
    <>
      <p>Choose a body, and pull the point to the height from which it falls. One curve serves for all bodies. Only the place on it differs.</p>
      <Choose names={NAMES.map((n) => BODIES[n].name)} at={NAMES.indexOf(body)} on={(i) => put({ body: NAMES[i], h })} label="A body" />
      <div className="duo">
      <svg ref={svg} viewBox="0 0 460 350" className="art art--square" role="group" aria-label="The speed after a fall, with air and without, for heights measured in the length ℓ">
        <path className="guide" d={`M${X(LEFT)} ${ONE}H${X(RIGHT)}M${X(0)} 40V310`} />
        <svg x={0} y={0} width={460} height={310} viewBox="0 0 460 310" overflow="hidden">
          <path className="way way--free" d={`M${X(LEFT)} ${Y((LEFT + Math.log10(2)) / 2).toFixed(1)}L${X(RIGHT)} ${Y((RIGHT + Math.log10(2)) / 2).toFixed(1)}`} />
        </svg>
        <path className="way" d={`M${curve}`} />
        <path className="axis" d={`M${X(LEFT)} 310H${X(RIGHT)}`} />
        {[
          [-2, "ℓ : 100"],
          [0, "ℓ"],
          [2, "100 ℓ"],
        ].map(([x, n]) => (
          <text key={n} x={X(Number(x))} y={340}>
            {n}
          </text>
        ))}
        <text x={X(RIGHT)} y={ONE + 26} style={{ textAnchor: "end" }}>
          final speed
        </text>
        <text x={X(0.45)} y={34} style={{ textAnchor: "end" }}>
          without air
        </text>
        <path className="guide" d={`M${X(e).toFixed(1)} ${Y(Math.log10(part)).toFixed(1)}V310`} />
        <Grip svg={svg} x={Number(X(e).toFixed(1))} y={Number(Y(Math.log10(part)).toFixed(1))} now={h} min={LOW} max={HIGH} says={metres(h)} kind="a" label="The height of the fall" move={(x) => setH(l * 10 ** (LEFT + (x - L) / U))} nudge={(d) => setH(h * 10 ** (d * 0.1))} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "18em" } as React.CSSProperties}>
        <p className="big">
          {name[0].toUpperCase() + name.slice(1)} falls {metres(h)}. {verdict}
        </p>
        <p>
          The height is {times}, for ℓ is about {l < 1 ? `${l * 100} centimetres` : `${l} metres`}. The fall takes {tell(t)} seconds, {lost < 0.005 && off < 0.01 ? "hardly longer than without air" : `and ${tell(free)} without air`}. The body arrives with {said(speed)} metres per second{fast - speed < 0.005 * fast ? "" : `, and not with ${said(fast)}`}. That is {part > 0.995 ? "as good as" : `${Math.round(part * 100)} percent of`} its final speed.
        </p>
        {body === "drop" && part > 0.99 && <p>Doubling this height would add less than one percent of the final speed.</p>}
      </div>
      </div>
      <p className="lab" style={{ marginTop: 12 }}>Estimated: the lengths ℓ come from the mass, the width and usual values for the shape. The push of the air is taken to go with the square of the speed.</p>
    </>
  );
}
