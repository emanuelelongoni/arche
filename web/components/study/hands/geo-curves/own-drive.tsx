"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import type { P } from "../geo-triangle/plane";
import "../geo-triangle/triangle.css";
import { driver, gcd, road } from "./road";

const PER = 120;
/** A driver whose wheel swings by a cos s around the constant c. */
export default function OwnDrive() {
  const [a, swing] = useState(1);
  const [k, hold] = useState(2);
  const [n, go] = useState(3);
  const c = k / 12;
  const way = road(driver(a, c), 2 * Math.PI * n, PER * n);
  const one = way.slice(0, PER + 1);
  const xs = way.map((p) => p[0]), ys = way.map((p) => p[1]);
  const [l, r, b, t] = [Math.min(...xs), Math.max(...xs), Math.min(...ys), Math.max(...ys)];
  const v = seen(Math.min(400 / (r - l), 350 / (t - b), 60), [(l + r) / 2, (b + t) / 2]);
  const q = 12 / gcd(k, 12), step = one[PER], shift = Math.hypot(...step);
  const turns = k % 12 !== 0;
  return (
    <>
      <Dial id="drive-a" label={<>Strength of the swing {dec(a, 2)}</>} value={a} min={0} max={3} step={0.01} on={swing} says={dec(a, 2)} />
      <Dial id="drive-c" label={<>Held to the left by {k}/12</>} value={k} min={0} max={12} on={hold} says={`${k} twelfths`} />
      <Dial id="drive-n" label={<>Periods {n}</>} value={n} min={1} max={12} on={go} says={String(n)} />
      <div className="duo duo--even">
        <Sheet says="The road. The piece that is driven in the first period of the record is thick">
          <path className="hair" d={v.d(way, false)} />
          <path className="with" d={v.d(one, false)} />
          {Array.from({ length: n + 1 }, (_, i) => <circle key={i} className={i ? "crumb" : "tick"} cx={v.x(way[i * PER] as P)} cy={v.y(way[i * PER] as P)} r={i ? 4 : 6} />)}
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <p>The record is {dec(a, 2)} cos s{k ? ` + ${k}/12` : ""}. In one period the direction turns by {k}/12 of a full turn.</p>
          {a === 0 && k > 0 ? <p>The record is constant, and the road is a circle{k === 12 ? "" : `. It closes for the first time after ${12 / gcd(k, 12)}${gcd(k, 12) === k ? "" : `/${k / gcd(k, 12)}`} periods`}.</p>
            : turns ? <p>{n % q === 0 ? `Home after ${q} periods.` : `At the end of period ${n} the driver is not at home. After every ${q} periods the place, the direction and the record are as at the start.`}</p>
            : shift < 0.02 ? <p>Here the shift is almost 0, only {dec(shift, 3)}. Somewhere very near to this strength the driver comes home after each period.</p>
            : <p>So each period only shifts the road, by {dec(shift, 2)}. The driver runs away.</p>}
        </div>
      </div>
    </>
  );
}
