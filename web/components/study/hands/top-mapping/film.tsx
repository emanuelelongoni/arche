"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { fading, ridge } from "./maps";
import "./mapping.css";

const [L, W, N] = [60, 520, 65];
const [BASE, H] = [268, 130];
const [LAST, TX] = [60, 520];
const x = (u: number) => L + W * u;

/** A strip of pixels, its brightness as a graph, a pixel to watch, and the time. */
export default function Film() {
  const [fades, choose] = useState(0);
  const [u, setU] = useState(12);
  const [pixel, setPixel] = useState(20);
  const svg = useRef<SVGSVGElement>(null);
  // The time goes from 1 down to 1/1000, each step by the same factor.
  const t = 10 ** (-u / 20);
  const f = fades ? fading : ridge;
  const at = pixel / 100;
  const time = (v: number) => setU(clamp(Math.round(v), 0, LAST));
  const watch = (v: number) => setPixel(clamp(Math.round(v), 0, 100));
  // The brightest place: x = t, and for √x · 2tx/(t² + x²) the zero of the derivative, x = √3 t, or the right edge.
  const peak = fades ? Math.min(Math.sqrt(3) * t, 1) : t;
  const places = [...Array.from({ length: 201 }, (_, k) => k / 200), peak].sort((a, b) => a - b);
  const top = f(t, peak);
  return (
    <>
      <p>Run the clip back towards the time 0, and watch your pixel. Each block of the strip is as bright as the brightest point in it. The marked point on the graph and the number below belong to your exact pixel.</p>
      <Choose names={["the spot keeps its light", "the spot fades (brightness multiplied by √x)"]} at={fades} on={choose} label="The clip" />
      <svg ref={svg} viewBox="0 0 640 370" className="art maps" role="group" aria-label="A strip of pixels and the graph of its brightness">
        {Array.from({ length: N }, (_, k) => {
          const from = k / N;
          // The brightest place of the block, so that the spot is seen also when it is narrower than a block.
          const p = clamp(peak, from, from + 1 / N);
          return (
            <g key={k}>
              <rect className="night" x={x(from)} y={18} width={W / N + 0.4} height={64} />
              <rect className="lit" x={x(from)} y={18} width={W / N + 0.4} height={64} opacity={Math.round(f(t, p) * 1000) / 1000} />
            </g>
          );
        })}
        <path className="frame" d={`M${L} ${BASE - H}V${BASE}H${L + W}`} />
        <path className="line" d={`M${places.map((p) => `${x(p).toFixed(1)} ${(BASE - H * f(t, p)).toFixed(1)}`).join("L")}`} />
        <circle className="pt pt--other" cx={x(peak)} cy={BASE - H * top} r="6" />
        <path className="thin dash" d={`M${x(at)} 82V${BASE}`} />
        <circle className="pt" cx={x(at)} cy={BASE - H * f(t, at)} r="6" />
        <text x={L - 14} y={BASE - H + 5}>1</text>
        <text x={L - 14} y={BASE + 5}>0</text>
        <Grip svg={svg} x={x(at)} y={BASE} now={at} min={0} max={1} says={`the pixel ${dec(at)}`} kind="a" label="Your pixel" move={(p) => watch(((p - L) / W) * 100)} nudge={(d) => watch(pixel + d)} />
        <path className="frame" d={`M${L} 334H${L + TX}`} />
        <text x={L + TX} y={362} style={{ textAnchor: "end" }}>towards the time 0</text>
        <Grip svg={svg} x={L + (TX * u) / LAST} y={334} now={u} min={0} max={LAST} says={`the time ${dec(t, 6)}, rounded`} kind="b" label="The time" move={(p) => time(((p - L) * LAST) / TX)} nudge={(d) => time(u + d)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.2em" } as React.CSSProperties}>
        <p className="big">At the time {dec(t, 6)} your pixel {dec(at)} has the brightness {dec(f(t, at))}.</p>
        <p>The brightest place is {dec(peak, 6)}. There the brightness is {dec(top)}. The time, this place and the brightnesses are rounded.</p>
      </div>
    </>
  );
}
