"use client";

import { useRef } from "react";
import { Choose, Grip, Mixed, Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { bound, fair, plan, value, type P } from "./bakery";
import "./inequalities.css";

const own = kept<{ x: P; y: P; b: P }>({ x: [1, 1], y: [3, 2], b: [4, 6] });
const n1 = (v: number) => +v.toFixed(1);
const half = (v: number) => Math.round(v * 2) / 2;

/** One quadrant with a point to pull. */
function Quadrant({ at, on, area, level, kind, label, says, names, most }: { at: P; on: (p: P) => void; area: P[]; level: (t: number) => P; kind: "a" | "b"; label: string; says: string; names: [string, string]; most: number }) {
  const svg = useRef<SVGSVGElement>(null);
  const S = 290 / most;
  const X = (v: number) => n1(32 + v * S);
  const Y = (v: number) => n1(318 - v * S);
  const top = Math.floor(most * 2) / 2;
  const put = (x: number, y: number) => on([clamp(half(x), 0, top), clamp(half(y), 0, top)]);
  const line = [level(-20), level(20)];
  return (
    <svg ref={svg} viewBox="0 0 340 340" className="art art--square halves" role="group" aria-label={label}>
      <svg x="32" y="10" width="300" height="308" viewBox="32 10 300 308">
        <path className="halves__one" d={"M" + area.map(([x, y]) => `${X(x)} ${Y(y)}`).join("L") + "Z"} />
        <path className="halves__level" d={`M${X(line[0][0])} ${Y(line[0][1])}L${X(line[1][0])} ${Y(line[1][1])}`} />
      </svg>
      <path className="axis" d="M32 10V318H332" />
      <text x={332} y={336} style={{ textAnchor: "end" }}>
        {names[0]}
      </text>
      <text x={36} y={22} data-start="">
        {names[1]}
      </text>
      <Grip svg={svg} x={X(at[0])} y={Y(at[1])} now={at[0]} min={0} max={top} says={says} kind={kind} label={label} move={(x, y) => put((x - 32) / S, (318 - y) / S)} nudge={(d, up) => put(at[0] + (up ? 0 : d / 2), at[1] + (up ? d / 2 : 0))} />
    </svg>
  );
}

/** A plan from below and prices from above. */
export default function Offers() {
  const { x, y, b } = own.use();
  const [h, k] = b;
  const [okX, okY] = [plan(x, b), fair(y)];
  const [v, w] = [value(x), bound(y, b)];
  // The corners of the plans: where the two borders cross, if they do so in the quadrant.
  const c = (k - h) / 2;
  const plans: P[] = c <= 0 ? [[0, 0], [k, 0], [0, k / 3]] : c >= h ? [[0, 0], [h, 0], [0, h]] : [[0, 0], [h, 0], [h - c, c], [0, k / 3]];
  const prices: P[] = [[20, 20], [20, 0], [5, 0], [2, 1], [0, 3], [0, 20]];
  const pair = (p: P) => (
    <>
      (<Mixed v={p[0]} />, <Mixed v={p[1]} />)
    </>
  );
  const GIVEN: { name: string; x: P; y: P }[] = [
    { name: "a first try", x: [1, 1], y: [3, 2] },
    { name: "only cake", x: [0, 2], y: [0, 3] },
    { name: "too much", x: [4, 1], y: [2, 0.5] },
  ];
  return (
    <>
      <p>
        The bakery has <Scrub value={h} min={1} max={8} px={20} label="Hours in the oven" on={(t) => own.set({ b: [t, k] })} /> hours and <Scrub value={k} min={1} max={15} px={16} label="Kilograms" on={(t) => own.set({ b: [h, t] })} /> kilograms. Pull the plan up and the prices down. On each broken line the value stays the same.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.x.join() === x.join() && g.y.join() === y.join())} on={(i) => own.set({ x: GIVEN[i].x, y: GIVEN[i].y })} label="A plan and prices to begin with" />
      <div className="duo duo--even">
        <div>
          <Quadrant at={x} on={(p) => own.set({ x: p })} area={plans} level={(t) => [x[0] + 5 * t, x[1] - 3 * t]} kind="a" label="The plan" says={`${x[0]} trays of bread and ${x[1]} of cake`} names={["bread", "cake"]} most={Math.max(5, Math.min(h, k) + 1)} />
          <p>
            The plan {pair(x)} {okX ? <>earns <b><Mixed v={v} /></b>.</> : "needs more than there is."}
          </p>
        </div>
        <div>
          <Quadrant at={y} on={(p) => own.set({ y: p })} area={prices} level={(t) => [y[0] + k * t, y[1] - h * t]} kind="b" label="The prices" says={`${y[0]} for an hour and ${y[1]} for a kilogram`} names={["price of an hour", "price of a kilogram"]} most={6.5} />
          <p>
            The prices {pair(y)} {okY ? <>prove the bound <b><Mixed v={w} /></b>.</> : "are too low: with them the sum does not reach the earnings of every tray."}
          </p>
        </div>
      </div>
      <div aria-live="polite" style={{ minHeight: "4.5em" }}>
        <p className="big">
          {!okX || !okY ? (
            "A possible plan and sufficient prices are needed."
          ) : v === w ? (
            <>
              They meet at <Mixed v={v} />. Both are the best.
            </>
          ) : (
            <>
              <Mixed v={v} /> ≤ best value ≤ <Mixed v={w} />
            </>
          )}
        </p>
      </div>
    </>
  );
}
