"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import "../geo-helly/helly.css";
import "../geo-conics/conics.css";
import "./triangle.css";

import { by, far, len, tangentChord, unit, type P } from "./plane";
import { seen } from "./seen";

const v = seen(22, [0, 0]);
const COINS = [3, 4, 5];

/** A coin in a ring: three chords that touch the coin, one after the other. */
export default function OwnRing() {
  const [k, choose] = useState(0);
  const [d, shift] = useState(2);
  const [a, walk] = useState(0);
  const r = COINS[k];
  const most = 8 - r;
  const c: P = [0, -Math.min(d, most)];
  const p = by(8, unit(90 + a));
  const q = tangentChord(p, c, r);
  const s = tangentChord(q, c, r);
  const end = tangentChord(s, c, r);
  const gap = far(end, p);
  const touches = far(p, q) < 1e-6; // the coin touches the ring here: the chords have shrunk to a point
  const closed = gap < 1e-6 && !touches;
  const right = 64 - 16 * r;
  return (
    <>
      <Choose names={COINS.map((x) => `coin ${x}`)} at={k} on={(i) => { choose(i); shift(Math.min(d, 8 - COINS[i])); }} label="The radius of the coin" />
      <div className="duo duo--even">
        <Sheet says={touches ? "The coin touches the ring at the first corner. There is no chord to draw." : closed ? "Three chords of the ring touch the coin and form a triangle." : "Three chords of the ring touch the coin, but the third one does not come back to the first corner."}>
          <circle className="hair" cx={v.x([0, 0])} cy={v.y([0, 0])} r={8 * v.s} />
          <circle className="coin" cx={v.x(c)} cy={v.y(c)} r={r * v.s} />
          <path className={closed ? "with" : "against"} d={v.d([p, q, s, end], false)} />
          <circle className="spot" cx={v.x(p)} cy={v.y(p)} r={6} />
          {!closed && !touches && <circle className="hair" cx={v.x(end)} cy={v.y(end)} r={6} />}
          <circle className="spot" cx={v.x([0, 0])} cy={v.y([0, 0])} r={2.5} />
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <Dial id="ring-shift" label={<>The centres are {dec(len(c), 2)} apart</>} value={-c[1]} min={0} max={most} step={0.25} on={shift} says={`${dec(len(c), 2)} apart`} />
          <Dial id="ring-walk" label="Where the first corner is" value={a} min={0} max={360} step={5} on={walk} says={`${a} degrees`} />
          <p>{touches ? "The coin touches the ring at this corner. There is no chord to draw." : closed ? "The third chord comes back to the first corner. The triangle is closed." : `The third chord misses the first corner. The gap is ${dec(gap, 2)}.`}</p>
          <p>{closed ? "Now move the first corner around the ring." : right < 0 ? "Try all places for this coin." : "Look for a distance for which it closes."}</p>
        </div>
      </div>
    </>
  );
}
