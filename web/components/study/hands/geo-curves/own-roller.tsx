"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import type { P } from "../geo-triangle/plane";
import "../geo-triangle/triangle.css";
import { roller, rolled } from "./road";

const SHAPES: [string, P[]][] = [["round", roller(0, true)], ["three arcs", roller(3, true)], ["five arcs", roller(5, true, 72)], ["smooth, third wave", roller(3, false)], ["smooth, fifth wave", roller(5, false)]];
const v = seen(110, [0, 1]);
/** A roller between the floor and a board. */
export default function OwnRoller() {
  const [i, choose] = useState(1);
  const [a, turn] = useState(10);
  const { now, middle, width, touch } = rolled(SHAPES[i][1], (a * Math.PI) / 180);
  const all = Array.from({ length: 120 }, (_, k) => rolled(SHAPES[i][1], (k * Math.PI) / 60).middle);
  return (
    <>
      <Choose names={SHAPES.map((x) => x[0])} at={i} on={choose} label="The roller" />
      <Dial id="roller-turn" label={<>Turned by {a}°</>} value={a} min={0} max={360} step={2} on={turn} says={`${a} degrees`} />
      <div className="duo duo--even">
        <Sheet says="A roller between the floor and a board">
          <path className="tri-side" d={v.d([[-3, 0], [3, 0]], false)} />
          <path className="tri-side" d={v.d([[-3, width], [3, width]], false)} />
          <path className="coin" d={v.d(now)} />
          <path className="against" d={v.d([[touch, 0], [touch, width]], false)} />
          <circle className="tick" cx={v.x([0, middle])} cy={v.y([0, middle])} r={5} />
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <p>The board is {dec(width, 2)} above the floor, now and always.</p>
          <p>The middle is {dec(middle, 3)} above the floor. {i ? `While the roller turns, it moves between ${dec(Math.min(...all), 3)} and ${dec(Math.max(...all), 3)}.` : "It stays there."}</p>
          <p>The points of contact with the floor and with the board always lie on one upright line.</p>
        </div>
      </div>
    </>
  );
}
