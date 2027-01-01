"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import type { P } from "../geo-triangle/plane";
import "../geo-triangle/triangle.css";
import { bends, dot, frame, held, summits, WAYS } from "./road";

const N = 1000;
const NUMBER = ["no", "one", "two", "three", "four", "five"];
/** A closed way in space, held in different ways, and its summits. */
export default function OwnSummits() {
  const [i, choose] = useState(0);
  const [a, round] = useState(20);
  const [b, tilt] = useState(50);
  const [n, many] = useState(200);
  const way = WAYS[i][1];
  const [right, , up] = frame((a * Math.PI) / 180, (b * Math.PI) / 180);
  const flat = way.map((p): P => [dot(p, right), dot(p, up)]);
  const xs = flat.map((p) => p[0]), ys = flat.map((p) => p[1]);
  const size = Math.max(...xs) - Math.min(...xs), high = Math.max(...ys) - Math.min(...ys);
  const v = seen(Math.min(380 / Math.max(size, 0.01), 320 / Math.max(high, 0.01), 150), [(Math.max(...xs) + Math.min(...xs)) / 2, (Math.max(...ys) + Math.min(...ys)) / 2]);
  const h = way.map((p) => dot(p, up)), level = h.some((x, k) => Math.abs(x - h.at(k - 1)!) < 1e-6);
  const top = level ? [] : summits(way, up), K = bends(way).reduce((s, x) => s + x, 0);
  const mean = held(way, n, N);
  const places = new Set(top.map((k) => flat[k].map((x) => x.toFixed(3)).join())).size;
  return (
    <>
      <Choose names={WAYS.map((x) => x[0])} at={i} on={choose} label="The way" />
      <Dial id="summits-a" label="Turn it" value={a} min={0} max={359} on={round} says={`${a} degrees`} />
      <Dial id="summits-b" label="Tilt it" value={b} min={-89} max={89} on={tilt} says={`${b} degrees`} />
      <Dial id="summits-n" label={<>Hold it in {n} ways</>} value={n} min={20} max={N} step={20} on={many} says={String(n)} />
      <div className="duo duo--even">
        <Sheet says="The way seen from the side, with its summits marked">
          <path className="tri-side" d={v.d(flat)} />
          {flat.map((p, k) => <circle key={k} className={top.includes(k) ? "tick" : "crumb"} cx={v.x(p)} cy={v.y(p)} r={top.includes(k) ? 7 : 3.5} />)}
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <p>{level ? "Held like this a side is level. Turn it a little to count the summits." : `Held like this it has ${top.length} ${top.length === 1 ? "summit" : "summits"}, the large ${top.length === 1 ? "point" : "points"}.${places < top.length ? ` In this view one sees only ${NUMBER[places]} of them, because some lie behind each other.` : ""}`}</p>
          <p>Over {n} ways to hold it, all without a level side, the mean number of summits is {dec(mean, 3)}. Times 360° this is {dec(360 * mean, 0)}°.</p>
          <p>The outer angles add up to {dec(K, 1)}°.</p>
        </div>
      </div>
    </>
  );
}
