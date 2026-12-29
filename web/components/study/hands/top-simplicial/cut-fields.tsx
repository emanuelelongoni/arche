"use client";

import { useState } from "react";
import { HEXAGON, fieldTowns, onTyre, town, type Place } from "./net";
import { FIELDS, PLACES, Tyre, press, road, shape, spot } from "./tyre";

const AROUND: Place[] = [[1, 0], [1, 1], [0, 1], [-1, 0], [-1, -1], [0, -1]];
const HOMES = Array.from({ length: 11 * 9 }, (_, i): Place => [(i % 11) - 5, Math.floor(i / 11) - 4]).filter((p) => town(0, p) === 0);
const some = (n: number) => (n === 1 ? "One field" : `${n} fields`);

/** The trip around town 0. The reader cuts fields out of the tyre, and sees whether it is still a border. */
export default function CutFields() {
  const [gone, set] = useState<number[]>([]);
  const toggle = (f: number) => set(gone.includes(f) ? gone.filter((g) => g !== f) : [...gone, f]);
  const inner = gone.filter((f) => HEXAGON.has(f)).length;
  const outer = gone.length - inner;
  return (
    <>
      <p>The trip 1 → 3 → 2 → 6 → 4 → 5 → 1 goes around the six fields at town 0. Touch any field, inside or outside, to cut it out. Each field is on the map many times.</p>
      <div className="duo">
        <Tyre
          start={0}
          label="The unrolled map with the trip around town 0"
          land={FIELDS.map((f) => {
            const n = onTyre(0, f);
            return <path key={f.join()} className={gone.includes(n) ? "out" : HEXAGON.has(n) ? "land" : "touch"} d={shape(f)} />;
          })}
        >
          {HOMES.flatMap(([a, b]) => AROUND.map(([x, y], i) => <path key={`${a},${b},${i}`} className="step" d={road([a + x, b + y], [a + AROUND[(i + 1) % 6][0], b + AROUND[(i + 1) % 6][1]])} />))}
          {FIELDS.map((f) => {
            const n = onTyre(0, f);
            // Only one of the copies is reached with the keys.
            const first = FIELDS.find((g) => onTyre(0, g) === n && Math.abs(g[0]) + Math.abs(g[1]) < 4);
            return (
              <g key={f.join()} {...press(() => toggle(n))} tabIndex={first === f ? 0 : -1} aria-pressed={gone.includes(n)} aria-label={`The field ${fieldTowns(n).join(", ")}`}>
                <path className="touch" d={shape(f)} />
              </g>
            );
          })}
          {PLACES.filter((p) => town(0, p) === 0).map((p) => (
            <circle key={p.join()} className="home" cx={spot(p)[0]} cy={spot(p)[1]} r={16} />
          ))}
        </Tyre>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "12.5em" } as React.CSSProperties}>
            <p className="lab">{gone.length ? `${some(gone.length)} cut out: ${inner} of the six inside, ${outer} of the eight outside` : "Nothing is cut out"}</p>
            {!gone.length ? (
              <>
                <p className="big">The trip is a border, in two ways.</p>
                <p>It is the border of the six fields inside. With the opposite signs it is also the border of the eight fields outside.</p>
              </>
            ) : !inner || !outer ? (
              <>
                <p className="big">The trip is still a border.</p>
                <p>
                  {inner ? "The six fields inside are no longer complete. But the eight outside are all there, and the trip is their border, from the other side." : "The fields outside are no longer complete. But the six inside are all there, and the trip is their border."}
                  {gone.length > 1 && " You may cut out more on this side, and nothing changes for the trip."}
                </p>
              </>
            ) : (
              <>
                <p className="big">Now the trip is no border any more.</p>
                <p>A field is missing on each side. Only the inside and the outside had this trip as their border, and combinations of both, and each of these needs one of the missing fields.</p>
              </>
            )}
          </div>
          <p className="hands__acts">
            <button type="button" className="drill__link" disabled={!gone.length} onClick={() => set([])}>
              Put all fields back
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
