"use client";

import { useId, useRef, useState, type CSSProperties } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { blind, borders, factor, legendre } from "./legendre";
import "./window.css";

const [CX, CY, R] = [190, 190, 160];
const RAD = Math.PI / 180;
/** The point of the rim at so many degrees from the north pole, to the right. */
const rim = (deg: number) => [+(CX + R * Math.sin(deg * RAD)).toFixed(2), +(CY - R * Math.cos(deg * RAD)).toFixed(2)];

/** A globe seen from the side, with a round pattern, and a round window that can be moved along the rim. */
export default function Window() {
  const [order, setOrder] = useState(3);
  const [size, setSize] = useState(40);
  const [at, setAt] = useState(30);
  const svg = useRef<SVGSVGElement>(null);
  const clip = useId();

  const share = factor(order, Math.cos(size * RAD));
  const misses = Math.abs(share) < 1e-9;
  const centre = legendre(order, Math.cos(at * RAD));
  const edges = [-1, ...borders(order), 1];
  const sizes = blind(order);
  const [[x, y], [x1, y1], [x2, y2]] = [rim(at), rim(at - size), rim(at + size)];
  const put = (deg: number) => setAt(clamp(Math.round(deg), 0, 180));
  return (
    <>
      <p>
        The round pattern of order <Scrub value={order} min={0} max={6} label="Order" on={setOrder} />, under a window that reaches{" "}
        <Scrub value={size} min={10} max={90} px={5} show={(v) => `${dec(v, Number.isInteger(v) ? 0 : 1)}°`} label="Size of the window" on={setSize} /> from its centre. Move the window along the edge of the globe.
      </p>
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 380 380" className="art art--square" role="group" aria-label="The globe from the side, with the pattern and the window">
          <clipPath id={clip}>
            <circle cx={CX} cy={CY} r={R} />
          </clipPath>
          <g clipPath={`url(#${clip})`}>
            {edges.slice(1).map((top, i) => (order - i) % 2 === 1 || <rect key={i} className="globe-dark" x={CX - R} width={2 * R} y={+(CY - R * top).toFixed(2)} height={+(R * (top - edges[i])).toFixed(2)} />)}
          </g>
          <circle className="globe-edge" cx={CX} cy={CY} r={R} />
          <path className="globe-window" d={`M${x1} ${y1}A${R} ${R} 0 0 1 ${x2} ${y2}Z`} />
          <Grip svg={svg} x={x} y={y} now={at} min={0} max={180} says={`${at}° from the north pole`} kind="b" label="Centre of the window" move={(px, py) => put(Math.atan2(Math.max(0, px - CX), CY - py) / RAD)} nudge={(d, upright) => put(at + (upright ? -5 : 5) * d)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as CSSProperties}>
          <p className="big">Average under the window: {dec(share * centre, 3)}</p>
          <p>At the centre of the window the pattern has the value {dec(centre, 3)}.</p>
          <p>
            {misses
              ? "The factor is 0. Wherever the window lies, light and dark cancel in it, and no pattern of this order can be seen."
              : `The factor is ${dec(share, 3)}. Wherever the window lies, the average is this number times the value at the centre.`}
          </p>
          {sizes.length ? (
            <>
              <p>Windows that miss order {order}:</p>
              <Choose names={sizes.map((s) => `${dec(s, s === 90 ? 0 : 1)}°`)} at={sizes.indexOf(size)} on={(i) => setSize(sizes[i])} label="Windows that miss this order" />
            </>
          ) : (
            <p>No window misses order {order}.</p>
          )}
        </div>
      </div>
    </>
  );
}
