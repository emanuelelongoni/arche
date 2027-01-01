"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import "../geo-triangle/triangle.css";
import { beads, circle, trace } from "./round";

const v = seen(30);
const R = 6;

/** How far the coin with the radius r can go out of the middle. */
const most = (r: number) => Math.min(5, Math.round((R - r - 0.1) * 10) / 10);

/** Beads between a ring of radius 6 and a coin that can be moved. */
export default function OwnBeads() {
  const [r, coin] = useState(1);
  const [d, push] = useState(1);
  const [n, count] = useState(4);
  const [start, begin] = useState(180);
  const { list, half } = beads(R, r, d, n, start);
  const each = (half * 360) / Math.PI;
  const total = n * each;
  const rest = total - 360 * Math.round(total / 360);
  const home = Math.abs(rest) < 1e-6;
  const q = Math.round(total / 360);
  const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
  const times = home ? gcd(n, q) : 1;
  const turns = (k: number) => (k === 1 ? "1 full turn" : `${k} full turns`);
  // enough decimals to see a small gap
  const gap = Math.abs(rest);
  const fine = home ? 2 : Math.max(2, 1 - Math.floor(Math.log10(gap)));
  return (
    <>
      <Dial id="beads-coin" label={<>Radius of the coin {dec(r, 1)}</>} value={r} min={0.5} max={4} step={0.1} on={(x) => { coin(x); push(Math.min(d, most(x))); }} says={dec(r, 1)} />
      <Dial id="beads-push" label={<>Out of the middle by {dec(d, 1)}</>} value={d} min={0} max={most(r)} step={0.1} on={push} says={dec(d, 1)} />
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
          <p>{!home ? "The next bead would not be the first one." : times > 1 ? `The next bead would be the first one again. But the ring closed before: the chain of ${n / times} beads has run ${times} times.` : `The next bead would be the first one again. The ring closes with ${n} beads${q > 1 ? ` after ${q} rounds` : ""}.`}</p>
          <p>If one gives both circles one centre, each bead is the one before, turned by about {dec(each, fine)}°. {home ? `${n} times the angle is ${turns(q)}.` : q ? `${n} times the angle is about ${dec(gap, fine)}° ${rest > 0 ? "more" : "less"} than ${turns(q)}.` : `${n} times the angle is about ${dec(total, fine)}°.`}</p>
          <p>Move the first bead. {home ? (d < 1e-9 ? "The ring stays closed, and all beads keep their size." : "The ring stays closed, although the sizes change.") : `No first bead is reached again after ${n === 1 ? "this one step" : `these ${n} steps`}.`}</p>
          <p>The ring closes with four beads for the coin of radius 1 at the distance 1.</p>
        </div>
      </div>
    </>
  );
}
