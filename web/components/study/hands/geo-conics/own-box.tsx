"use client";

import { useState } from "react";
import { view } from "../geo-helly/field";
import { dec } from "../numbers";
import { Dial, Sheet } from "./parts";
import { A, B, box, dist, oval } from "./table";

const v = view(37);

/** The closed path with four bounces from any point of the edge. */
export default function OwnBox() {
  const [t, move] = useState(20);
  const [walls, show] = useState(false);
  const { path, corners } = box((t * Math.PI) / 180);
  const [l, m] = [dist(path[0], path[1]), dist(path[1], path[2])];
  return (
    <>
      <Dial id="start" label="The first point of the path" value={t} min={0} max={360} on={move} says={`${t} degrees`} />
      <div className="lamps"><label>
        <input type="checkbox" checked={walls} onChange={(e) => show(e.target.checked)} />{" "}Draw the tangents at the four bounces
      </label></div>
      <div className="duo duo--even">
        <Sheet says="A closed path with four bounces">
          <path className="body" d={v.d(oval(A, B))} />
          <path className="track track--soft" d={v.d(oval(A, B))} />
          {walls && (
            <>
              <path className="track track--soft" strokeDasharray="4 5" d={v.d(oval(5, 5))} />
              <path className="shy" d={v.d(corners)} />
            </>
          )}
          <path className="track" d={v.d(path)} />
          {path.map((p, i) => (
            <circle key={i} className={i ? "crumb" : "tick"} cx={v.x(p)} cy={v.y(p)} r={i ? 5 : 6.5} />
          ))}
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <p className="big">The way is {dec(2 * (l + m), 2)}.</p>
          <p>
            The sides are {dec(l, 2)} and {dec(m, 2)}, each twice.
          </p>
          {walls && (
            <p>
              The tangents form a rectangle with the sides {dec(dist(corners[0], corners[1]), 2)} and {dec(dist(corners[1], corners[2]), 2)}. Its corners are on the circle of radius 5.
            </p>
          )}
        </div>
      </div>
    </>
  );
}
