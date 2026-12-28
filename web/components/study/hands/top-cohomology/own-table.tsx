"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { places, town, type Place } from "../top-simplicial/net";
import { PLACES, Tyre, onMap, press, road, spot } from "../top-simplicial/tyre";
import { changed, met, onRoad, stepsOf, sum } from "./table";
import "./own-table.css";

const TRIPS = [
  { name: "1 → 2 → 3 → 1", steps: [0, 0, 4] },
  { name: "the same class, another way", steps: [2, 4, 4, 0] },
  { name: "1 → 3 → 5 → 1", steps: [1, 1, 2] },
  { name: "around a field", steps: [0, 1, 5] },
];
const START = 1;
const STILL = [0, 0, 0, 0, 0, 0, 0];
const next = ([a, b]: Place, s: number): Place => [a + (s === 1 ? 0 : 1), b + (s ? 1 : 0)];
const middle = (p: Place, q: Place) => [(spot(p)[0] + spot(q)[0]) / 2, (spot(p)[1] + spot(q)[1]) / 2];

/** The reader's own table without disagreement on the unrolled tyre: two numbers and seven clocks decide it, and a round trip adds it up. */
export default function OwnTable() {
  const [t, set] = useState({ x: 1, y: 0, clocks: STILL });
  const [trip, go] = useState(0);
  const { steps } = TRIPS[trip];
  const line = places(steps);
  const [a, b] = stepsOf(steps);
  const numbers = met(t, START, steps);
  const total = sum(numbers);
  const roads = changed(t);
  const wind = (i: number) => set({ ...t, clocks: t.clocks.map((c, j) => (j === i ? (c + 1) % 4 : c)) });
  const xy = t.x || t.y;
  return (
    <>
      <p>
        The table is{" "}
        <Scrub value={t.x} min={-3} max={3} label="How often f is taken" on={(x) => set({ ...t, x })} /> · <i>f</i> +{" "}
        <Scrub value={t.y} min={-3} max={3} label="How often g is taken" on={(y) => set({ ...t, y })} /> · <i>g</i>, plus the differences of seven clocks. Touch a town to put its clock forward by an hour. After 3 it shows 0 again. Then travel
      </p>
      <Choose names={TRIPS.map((g) => g.name)} at={trip} on={go} label="A round trip" />
      <div className="duo">
        <Tyre start={START} label="The unrolled tyre with a number on each road, for the direction to the right or upwards.">
          {steps.map((_, i) => (
            <path key={i} className="step" style={{ strokeWidth: 7 }} d={road(line[i], line[i + 1])} />
          ))}
          {PLACES.flatMap((p) =>
            [0, 1, 2].map((s) => {
              const q = next(p, s);
              if (!onMap(q)) return null;
              const [x, y] = middle(p, q);
              return (
                <g key={`${p.join()}/${s}`} className="toll">
                  <rect x={x - 9} y={y - 10} width={18} height={20} rx={7} />
                  <text x={x} y={y + 5.5}>
                    {signed(onRoad(t, town(START, p), s))}
                  </text>
                </g>
              );
            }),
          )}
          {PLACES.map((p) => {
            const i = town(START, p);
            const [x, y] = spot(p);
            return (
              <g key={p.join()} {...press(() => wind(i))} aria-label={`Town ${i}. Its clock shows ${t.clocks[i]}. Put it forward.`}>
                <circle className="place" data-wound={t.clocks[i] > 0 || undefined} cx={x} cy={y} r={15} />
                <text x={x} y={y + 6.5}>
                  {i}
                </text>
                <circle className="touch" cx={x} cy={y} r={20} />
              </g>
            );
          })}
        </Tyre>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
            <p className="lab">The clocks of the towns 0 to 6 show {t.clocks.join(", ")}.</p>
            <p className="big">
              {numbers.map((n, i) => (i ? `${n < 0 ? " − " : " + "}${Math.abs(n)}` : signed(n))).join("")} = {signed(total)}
            </p>
            {!xy ? (
              <p>{roads ? "This table comes from your clocks, and from nothing else. So it has the sum 0 on this trip and on every other round trip." : "Every road has the number 0. Touch a town, or change one of the two numbers above."}</p>
            ) : !a && !b ? (
              <p>Around a field the sum is 0, whatever you do. Neither the two numbers above nor the clocks can make a disagreement.</p>
            ) : (
              <>
                <p>
                  {roads ? `Your clocks have changed the numbers on ${roads} of the 21 roads, and not the sum. ` : "The clocks all show the same, so they change nothing. "}
                  The trip has the sum of steps ({signed(a)}, {signed(b)}), so the total is <span style={{ whiteSpace: "nowrap" }}>{signed(t.x)} · {a} + {signed(t.y)} · {b < 0 ? `(${signed(b)})` : b}</span>.
                </p>
                <p>{total ? "No other clocks could explain this table, since clocks give 0 on every round trip." : "This trip does not notice that the table is more than clocks. Another one does."}</p>
              </>
            )}
          </div>
          <p className="hands__acts">
            <button type="button" className="drill__link" disabled={!t.clocks.some((c) => c)} onClick={() => set({ ...t, clocks: STILL })}>
              All clocks to 0
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
