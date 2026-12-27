"use client";

import { useState } from "react";
import { Choose, signed } from "../kit";
import { corners, onTyre, places, town, type Field, type Place } from "../top-simplicial/net";
import { FIELDS, PLACES, Tyre, onMap, press, road, shape, spot } from "../top-simplicial/tyre";
import { closed, course, drift, heights, paid, tolls, ways } from "./river";
import "./own-table.css";
import "./own-river.css";

const START = 1;
const FROM: Field = [0, -1, 0];
const RIVERS = [
  { name: "across the tyre", from: FROM, steps: [0, 2, 0, 2, 0, 2, 1, 0] },
  { name: "around one lake", from: FROM, steps: [1, 2, 0, 1, 2, 0] },
  { name: "nothing yet", from: FROM, steps: [] },
];
const TRIPS = [
  { name: "1 → 2 → 3 → 1", steps: [0, 0, 4] },
  { name: "1 → 3 → 5 → 1", steps: [1, 1, 2] },
  { name: "around a field", steps: [0, 1, 5] },
];
const middle = (f: Field) => [0, 1].map((k) => Math.round((corners(f).reduce((s, p) => s + spot(p)[k], 0) / 3) * 10) / 10);
const inMap = (f: Field) => corners(f).every(onMap);
const pair = ([a, b]: Place) => `(${signed(a)}, ${signed(b)})`;
const and = (all: (string | number)[]) => (all.length < 2 ? all.join("") : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);

/** The reader's own river on the unrolled tyre, from field to field, and what a round trip on the roads pays to it. */
export default function OwnRiver() {
  const [{ from, steps }, set] = useState({ from: RIVERS[0].from, steps: RIVERS[0].steps });
  const [trip, go] = useState(0);
  const at = course(from, steps);
  const here = at.at(-1)!;
  const home = steps.length > 0 && closed(START, from, steps);
  const far = drift(from, steps);
  const table = tolls(START, from, steps);
  const tripSteps = TRIPS[trip].steps;
  const line = places(tripSteps);
  const [a, b] = line.at(-1)!;
  const pays = paid(table, START, tripSteps);
  const total = pays.reduce((s, n) => s + n, 0);
  const high = home ? heights(table) : null;
  const inside = high ? high.flatMap((h, i) => (h ? [i] : [])) : [];
  const next = ways(here).map((w, s) => ({ ...w, s })).filter((w) => steps.length < 40 && inMap(w.to));
  return (
    <>
      <p>Each point is a mill in its field. Lead your river from mill to mill: touch a field beside the last one. Fields with the same three towns are the same field of the tyre. Or begin with a river</p>
      <Choose names={RIVERS.map((r) => r.name)} at={RIVERS.findIndex((r) => r.from.join() === from.join() && r.steps.join() === steps.join())} on={(i) => set({ from: RIVERS[i].from, steps: RIVERS[i].steps })} label="A river to begin with" />
      <div className="duo">
        <Tyre
          start={START}
          label={`The unrolled tyre with your river, which has crossed ${steps.length} roads.`}
          land={FIELDS.filter((f) => onTyre(START, f) === onTyre(START, from)).map((f) => (
            <path key={f.join()} className="land" d={shape(f)} />
          ))}
        >
          {tripSteps.map((_, i) => (
            <path key={i} className="step" d={road(line[i], line[i + 1])} />
          ))}
          {FIELDS.filter(inMap).map((f) => (
            <circle key={f.join()} className="mill" cx={middle(f)[0]} cy={middle(f)[1]} r={3.4} />
          ))}
          {inside.length > 0 &&
            PLACES.filter((p) => high![town(START, p)]).map((p) => <circle key={p.join()} className="lake" cx={spot(p)[0]} cy={spot(p)[1]} r={17} />)}
          <path className="river" d={`M${at.map((f) => middle(f).join(" ")).join("L")}`} />
          <circle className="riverhead" cx={middle(here)[0]} cy={middle(here)[1]} r={7} />
          {next.map((w) => (
            <g key={w.s} {...press(() => set({ from, steps: [...steps, w.s] }))} aria-label={`To the field ${corners(w.to).map((p) => town(START, p)).sort().join(", ")}`}>
              <path className="touch" d={shape(w.to)} />
            </g>
          ))}
        </Tyre>
        <div>
          <Choose names={TRIPS.map((t) => t.name)} at={trip} on={go} label="A round trip that pays the tolls" />
          <div className="duo__say" aria-live="polite" style={{ "--say": "18em", marginTop: 12 } as React.CSSProperties}>
            {!steps.length ? (
              <p>Your river has not left its first mill. Each shaded field is this field.</p>
            ) : !home ? (
              <>
                <p className="big">Your river is still open.</p>
                <p>In its first and its last field the water comes from nowhere or goes nowhere, so there the tolls disagree. Lead it to one of the shaded fields. They are all the field where it began.</p>
              </>
            ) : (
              <>
                <p className="big">
                  The trip pays {pays.map((n, i) => (i ? `${n < 0 ? " − " : " + "}${Math.abs(n)}` : signed(n))).join("")} = {signed(total)}.
                </p>
                {high ? (
                  <p>
                    {inside.length
                      ? `Your river is closed on the map. It is the border of ${inside.length === 1 ? `the lake around town ${inside[0]}` : `the lakes around the towns ${and(inside)}`}, counted as often as the river goes around, with a sign. So no round trip pays anything.`
                      : "Your river has flowed back everywhere. It takes no toll on any road."}
                  </p>
                ) : (
                  <>
                    <p>
                      Your river has moved by {pair(far)} on the map and is home again. The trip has the sum of steps {pair([a, b])}. So it pays ({signed(a)} · {far[1] < 0 ? `(${signed(far[1])})` : far[1]} − {b < 0 ? `(${signed(b)})` : b} · {far[0] < 0 ? `(${signed(far[0])})` : far[0]}) / 7 = {signed(total)}, however the river winds.
                    </p>
                    <p>{total ? "So your river is not a border of lakes." : a || b ? "This trip runs along with the river. Take the other one to see that the river is no border." : "A trip around a field never pays. Take another one to see that the river is no border."}</p>
                  </>
                )}
              </>
            )}
          </div>
          <p className="hands__acts">
            <button type="button" className="drill__link" disabled={!steps.length} onClick={() => set({ from, steps: steps.slice(0, -1) })}>
              One step back
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
