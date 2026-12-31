"use client";

import { useState } from "react";
import { Dial } from "../geo-conics/parts";
import { Field } from "../geo-helly/field";
import "../geo-helly/helly.css";
import "../geo-conics/conics.css";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import type { P } from "../geo-triangle/plane";
import "../geo-triangle/triangle.css";
import { lane } from "./road";

const v = seen(36);
const START: [string, P[]][] = [
  ["a round trip", [[4, 0], [2, 1], [1, 4], [-2, 2], [-4, 0], [-1, -2], [2, -4]]],
  ["a figure eight", [[4, 0], [3, 3], [-1, -1], [-4, -2], [-4, 2], [-1, 1], [3, -3]]],
  ["a loop inside", [[5, 0], [2, 3], [0, 1], [1, -0.5], [1, 0.5], [0, -1], [2, -3]]],
];
/** A closed road through seven points of the reader, and a lane on its right. */
export default function OwnLanes() {
  const [i, choose] = useState(0);
  const [points, put] = useState(START[0][1]);
  const [d, wide] = useState(0.4);
  const { middle, line, length, turns, other, extra, sharp, still, tight } = lane(points, d);
  return (
    <>
      <Choose names={START.map((x) => x[0])} at={i} on={(k) => { choose(k); put(START[k][1]); }} label="Begin with" />
      <Dial id="lanes-d" label={<>Distance of the right lane {dec(d, 1)}</>} value={d} min={0} max={2} step={0.1} on={wide} says={dec(d, 1)} />
      <div className="duo duo--even">
        <Field v={v} points={points} move={(k, p) => put(points.map((x, j) => (j === k ? p : x)))} step={0.5} says="Seven points of a closed road">
          <path className="tri-side" d={v.d(middle)} />
          {!still && !tight && <path className="with" d={v.d(line)} />}
        </Field>
        <div className="duo__say" aria-live="polite">
          {still ? <p>At one place the speed on this road is 0 or too small to find a reliable direction. So no lane and no number of turns are shown. Move a point.</p> : tight ? <p>One bend of this road is too tight to be measured. Move a point.</p> : (
            <>
              <p>The road is {dec(length, 2)} long, and the right lane {dec(other, 2)}. The difference is {dec(other - length, 2)}.</p>
              <p>Divided by the distance {dec(d, 1)} and by 2π this is {d ? dec((other - length) / d / 2 / Math.PI, 2) : "not defined"}. The direction of the road makes {turns < 0 ? `${-turns} full turn${turns === -1 ? "" : "s"} to the right` : `${turns} full turn${turns === 1 ? "" : "s"}${turns ? " to the left" : ""}`}.</p>
              {sharp && <p>Some bend is too sharp for this lane. There it leads backwards, and so it is longer than the turns say, {extra < 0.005 ? "by less than 0.005" : `by ${dec(extra, 2)}`}.</p>}
            </>
          )}
        </div>
      </div>
    </>
  );
}
