"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { different, images } from "./layers";
import "./layers.css";

const [W, U] = [360, 162];

/** The reader turns three digits and sees whether the four images of the number are different. */
export default function Digits() {
  const [[b, c, d], set] = useState<number[]>([1, 1, 0]);
  const all = images(b, c, d);
  const m = different(b, c, d);
  const far = Math.max(1, ...all.map((z) => Math.abs(z.at)));
  const turn = (k: number) => (v: number) => set((old) => old.map((x, j) => (j === k ? v : x)));
  const places = all.map((z) => z.at).filter((at, k, a) => a.findIndex((z) => Math.abs(z - at) < 1e-9) === k).sort((p, q) => p - q);
  const sign = (s: number) => (s > 0 ? "+" : "−");
  const px = (at: number) => (W / 2 + (U * at) / far).toFixed(1);
  // As many decimals as it takes, so that no place looks like 0 or like its neighbour.
  let n = 2;
  while (n < 9 && (new Set(places.map((at) => at.toFixed(n))).size < places.length || places.some((at) => Math.abs(at) > 1e-9 && Number(at.toFixed(n)) === 0))) n++;
  const meet = places.some((at, k) => k > 0 && Math.round(10 * (Number(px(at)) - Number(px(places[k - 1])))) <= 100);
  return (
    <>
      <p>
        γ = <Scrub value={b} min={0} max={9} label="The first digit" on={turn(0)} /> · √2 + <Scrub value={c} min={0} max={9} label="The second digit" on={turn(1)} /> · √3 + <Scrub value={d} min={0} max={9} label="The third digit" on={turn(2)} /> · √6
      </p>
      <svg viewBox={`0 0 ${W} 178`} className="art" role="img" aria-label={`The four images of the number fall on ${m} different ${m === 1 ? "place" : "places"}`}>
        {all.map(({ u, v, at }, k) => {
          const [x, y] = [px(at), 26 + 34 * k];
          return (
            <g key={k}>
              <path d={`M10 ${y}H${W - 10}`} className="lay__ring" />
              <path d={`M${x} ${y}V160`} className="lay__fall" />
              <circle cx={x} cy={y} r={6} className={k ? "lay__open" : "lay__dot"} />
              <text x={at > 0 ? 14 : W - 14} y={y - 7} className="lay__t" style={{ textAnchor: at > 0 ? "start" : "end" }}>
                √2 {sign(u)}, √3 {sign(v)}
              </text>
              <circle cx={x} cy={160} r={5} className="lay__root" />
            </g>
          );
        })}
        <path d={`M4 160H${W - 4}`} className="lay__axis" />
      </svg>
      <div aria-live="polite">
        <p className="big">
          {m} different {m === 1 ? "image" : "images"}. {m === 4 ? "γ generates the whole field." : "γ does not generate the field."}
        </p>
        <p>
          On the axis, rounded: {places.map((at) => (Math.abs(at) < 1e-9 ? "0" : at.toFixed(n).replace("-", "−"))).join(", ")}.{meet ? " Some of these marks touch or overlap in the picture, but the numbers are different." : ""}
        </p>
        <p>
          {m === 4
            ? "Each choice of signs sends γ to another place. So its minimal polynomial has four roots."
            : m === 2
              ? `Only one digit is not 0. γ has the degree 2 and generates only the field of ${b ? "√2" : c ? "√3" : "√6"}.`
              : "γ = 0 stays in its place, whatever the signs are."}
        </p>
      </div>
    </>
  );
}
