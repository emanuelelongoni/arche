"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import "../geo-triangle/triangle.css";
import { beads, circle, trace } from "./round";

const v = seen(30);
const R = 6;

/** Beads between a ring of radius 6 and a coin that can be moved. */
export default function OwnBeads() {
  const [r, coin] = useState(1);
  const [d0, push] = useState(1);
  const [n, count] = useState(4);
  const [start, begin] = useState(180);
  const d = Math.min(d0, Math.round((R - r - 0.1) * 10) / 10);
  const { list, half } = beads(R, r, d, n, start);
  const each = (half * 360) / Math.PI;
  const total = n * each;
  const rest = total - 360 * Math.round(total / 360);
  const home = Math.abs(rest) < 1e-6;
  return (
    <>
      <Dial id="beads-coin" label={<>Radius of the coin {dec(r, 1)}</>} value={r} min={0.5} max={4} step={0.1} on={coin} says={dec(r, 1)} />
      <Dial id="beads-push" label={<>Out of the middle by {dec(d, 1)}</>} value={d0} min={0} max={5} step={0.1} on={push} says={dec(d, 1)} />
      <Dial id="beads-count" label={<>Beads: {n}</>} value={n} min={1} max={24} on={count} says={String(n)} />
      <Dial id="beads-start" label="Move the first bead" value={start} min={0} max={360} step={5} on={begin} says={`${start} degrees`} />
      <div className="duo duo--even">
        <Sheet says="A ring, a coin in it and a chain of beads between them">
          {list.map((k, j) => <path key={j} className={j === 0 ? "coin coin--last" : "coin"} d={trace(v, k)} />)}
          <path className="with" d={trace(v, circle([0, 0], R))} />
          <path className="with" d={trace(v, circle([d, 0], r))} />
          <circle className="crumb" cx={v.x([0, 0])} cy={v.y([0, 0])} r={2.6} />
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <p>{home ? `The next bead would be the first one again. The ring closes with ${n} beads${Math.round(total / 360) > 1 ? ` after ${Math.round(total / 360)} rounds` : ""}.` : "The next bead would not be the first one."}</p>
          <p>If one gives both circles one centre, each bead is the one before, turned by {dec(each, 2)}°. {n} times this is {dec(total, 1)}°.</p>
          <p>Move the first bead. {home ? (d < 1e-9 ? "The ring stays closed, and all beads keep their size." : "The ring stays closed, although the sizes change.") : "The ring does not close, wherever one begins."}</p>
          <p>The ring closes with four beads for the coin of radius 1 at the distance 1.</p>
        </div>
      </div>
    </>
  );
}
